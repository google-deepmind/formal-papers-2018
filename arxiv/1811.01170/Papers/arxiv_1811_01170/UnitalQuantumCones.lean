module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.QuantumCones

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Matrix.PosDef

/-!
# Unital Quantum Cones, Unital Bipolar Theorem, and Quantizations (Section 2.3)

Formalization of Section 2.3 (`\label{subsecUQC}`, `main.tex` lines
588–713) of Anar Dosi, *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170`): unital cones and unital quantum cones, algebraic
closures, Lemma `\label{lemPTT}`, matricial state space `S(C)` and Theorem `\label{tUBP}`, scalar
state space `S(c)` and the Paulsen–Tomforde order `*`-norm `‖·‖_e`, and minimal/maximal
quantizations `min c`, `max c`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Level-One Quantum Sets and Scalar Unital Cones -/

section LevelOne

variable {V : Type*}

/-- Quantum set supported at matrix level `1` by a scalar subset `s ⊆ V`. -/
def levelOneQuantumSet (s : Set V) : QuantumSet V
  | 1 => {M : Matrix (Fin 1) (Fin 1) V | M 0 0 ∈ s}
  | _ => ∅
/-- Scalar level-`1` slice `{v : V | Matrix.of (fun _ _ : Fin 1 ↦ v) ∈ C 1}` of `C`. -/
def levelOneSlice (C : QuantumSet V) : Set V :=
  {v : V | Matrix.of (fun (_ _ : Fin 1) ↦ v) ∈ C 1}

@[simp] theorem mem_levelOneQuantumSet_one (s : Set V) (M : Matrix (Fin 1) (Fin 1) V) :
    M ∈ levelOneQuantumSet s 1 ↔ M 0 0 ∈ s := Iff.rfl
@[simp] theorem levelOneQuantumSet_of_ne_one (s : Set V) {n : ℕ} (hn : n ≠ 1) :
    levelOneQuantumSet s n = ∅ := by
  cases n with | zero => rfl | succ k => cases k with | zero => exact absurd rfl hn | succ _ => rfl
@[simp] theorem mem_levelOneSlice_iff (C : QuantumSet V) (v : V) :
    v ∈ levelOneSlice C ↔ Matrix.of (fun (_ _ : Fin 1) ↦ v) ∈ C 1 := Iff.rfl
@[simp] theorem levelOneSlice_levelOneQuantumSet (s : Set V) :
    levelOneSlice (levelOneQuantumSet s) = s := by ext v; simp

theorem forall_mem_levelOneQuantumSet_iff (s : Set V)
    {P : ∀ n : ℕ, Matrix (Fin n) (Fin n) V → Prop} :
    (∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), x ∈ levelOneQuantumSet s n → P n x) ↔
      ∀ v ∈ s, P 1 (Matrix.of fun _ _ ↦ v) := by
  refine ⟨fun h v hv ↦ h 1 (Matrix.of fun _ _ ↦ v) hv, fun h n x hx ↦ ?_⟩
  by_cases hn : n = 1
  · subst hn
    exact (show Matrix.of (fun (_ _ : Fin 1) ↦ x 0 0) = x by
      ext i j; fin_cases i; fin_cases j; rfl) ▸ h (x 0 0) hx
  · rw [levelOneQuantumSet_of_ne_one s hn] at hx; exact hx.elim

theorem levelOneQuantumSet_mono {s t : Set V} (h : s ⊆ t) :
    levelOneQuantumSet s ⊆q levelOneQuantumSet t := fun n _ hx ↦ by
  by_cases hn : n = 1
  · subst hn; exact h hx
  · rw [levelOneQuantumSet_of_ne_one s hn] at hx; exact hx.elim

theorem levelOneQuantumSet_subset_iff {s : Set V} {C : QuantumSet V} :
    levelOneQuantumSet s ⊆q C ↔ s ⊆ levelOneSlice C :=
  QuantumSet.subset_def.trans (forall_mem_levelOneQuantumSet_iff s (P := fun n x ↦ x ∈ C n))

theorem levelOneQuantumSet_subset_hermitian_iff [Star V] {s : Set V} :
    levelOneQuantumSet s ⊆q QuantumSet.hermitian V ↔ s ⊆ {x : V | star x = x} := by
  rw [levelOneQuantumSet_subset_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ v)ᴴ = Matrix.of fun (_ _ : Fin 1) ↦ v := h hv
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) h1
  · change (Matrix.of fun (_ _ : Fin 1) ↦ v)ᴴ = Matrix.of fun (_ _ : Fin 1) ↦ v
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.conjTranspose_apply] using h hv

end LevelOne

section ScalarConesBasic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Algebraic (Archimedean) closure `c⁻ = ⋂_{r > 0} r • (c - {e})` of a scalar subset `c ⊆ V`. -/
def coneAlgClosure (e : V) (c : Set V) : Set V :=
  ⋂ (r : ℝ) (_ : 0 < r), (fun y : V ↦ r • (y - e)) '' c
/-- A scalar cone `c` is Archimedean (algebraically closed) if `c⁻ = c`. -/
def IsArchimedeanCone (e : V) (c : Set V) : Prop := coneAlgClosure e c = c
/-- A scalar cone `c ⊆ V` is separated if `0 ∈ c` and `c ∩ (-c) = {0}`. -/
def IsSeparatedCone (c : Set V) : Prop := (0 : V) ∈ c ∧ ∀ x ∈ c, -x ∈ c → x = 0

theorem mem_coneAlgClosure_iff {e : V} {c : Set V}
    (hsmul : ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃x : V⦄, x ∈ c → r • x ∈ c) {x : V} :
    x ∈ coneAlgClosure e c ↔ ∀ r : ℝ, 0 < r → x + (r : ℂ) • e ∈ c := by
  simp only [coneAlgClosure, Set.mem_iInter, Set.mem_image]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h r hr
    exact (show r • y = x + (r : ℂ) • e by rw [← hyx, smul_sub, Complex.coe_smul, sub_add_cancel]) ▸
      hsmul hr.le hy
  · refine ⟨r⁻¹ • (x + (r : ℂ) • e), hsmul (inv_nonneg.mpr hr.le) (h r hr), ?_⟩
    rw [smul_sub, smul_inv_smul₀ hr.ne', Complex.coe_smul, add_sub_cancel_right]

theorem subset_coneAlgClosure {e : V} {c : Set V}
    (hadd : ∀ ⦃x y : V⦄, x ∈ c → y ∈ c → x + y ∈ c)
    (hsmul : ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃x : V⦄, x ∈ c → r • x ∈ c)
    (he : e ∈ c) : c ⊆ coneAlgClosure e c := fun _ hx ↦
  (mem_coneAlgClosure_iff hsmul).mpr fun _ hr ↦ by
    rw [Complex.coe_smul]; exact hadd hx (hsmul hr.le he)

end ScalarConesBasic

section ScalarUnitalCones

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]

/-- A scalar cone `c ⊆ V` is unital with respect to `e : V` if `c ⊆ V_h`, `c` is closed under
addition and `ℝ≥0`-scaling, and every `x ∈ V_h` admits `r > 0` with `x + r • e ∈ c`. -/
def IsUnitalCone (e : V) (c : Set V) : Prop :=
  (c ⊆ {x : V | star x = x}) ∧
  (∀ ⦃x y : V⦄, x ∈ c → y ∈ c → x + y ∈ c) ∧
  (∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃x : V⦄, x ∈ c → r • x ∈ c) ∧
  (∀ x : V, star x = x → ∃ r : ℝ, 0 < r ∧ x + (r : ℂ) • e ∈ c)

namespace IsUnitalCone
theorem star_eq {e : V} {c : Set V} (hc : IsUnitalCone e c) {x : V} (hx : x ∈ c) : star x = x :=
  hc.1 hx
theorem add_mem {e : V} {c : Set V} (hc : IsUnitalCone e c) {x y : V} (hx : x ∈ c) (hy : y ∈ c) :
    x + y ∈ c := hc.2.1 hx hy
theorem smul_mem {e : V} {c : Set V} (hc : IsUnitalCone e c) {r : ℝ} (hr : 0 ≤ r) {x : V}
    (hx : x ∈ c) : r • x ∈ c := hc.2.2.1 hr hx
theorem exists_add_smul_mem {e : V} {c : Set V} (hc : IsUnitalCone e c) {x : V} (hx : star x = x) :
    ∃ r : ℝ, 0 < r ∧ x + (r : ℂ) • e ∈ c := hc.2.2.2 x hx
theorem unit_mem {e : V} {c : Set V} (hc : IsUnitalCone e c) : e ∈ c := by
  obtain ⟨r, hr, hmem⟩ := hc.exists_add_smul_mem (star_zero V)
  rw [zero_add, Complex.coe_smul] at hmem
  exact inv_smul_smul₀ hr.ne' e ▸ hc.smul_mem (inv_nonneg.mpr hr.le) hmem
theorem star_unit {e : V} {c : Set V} (hc : IsUnitalCone e c) : star e = e := hc.star_eq hc.unit_mem
theorem zero_mem {e : V} {c : Set V} (hc : IsUnitalCone e c) : (0 : V) ∈ c := by
  simpa using hc.smul_mem le_rfl hc.unit_mem
theorem sub_span_hermitian {e : V} {c : Set V} (hc : IsUnitalCone e c) {x : V} (hx : star x = x) :
    ∃ a ∈ c, ∃ b ∈ c, x = a - b :=
  let ⟨r, hr, hmem⟩ := hc.exists_add_smul_mem hx
  ⟨x + (r : ℂ) • e, hmem, (r : ℂ) • e,
    by rw [Complex.coe_smul]; exact hc.smul_mem hr.le hc.unit_mem, by abel⟩
end IsUnitalCone

theorem IsUnitalCone.absorbent_sub_unit [StarModule ℂ V] {e : V} {c : Set V}
    (hc : IsUnitalCone e c) : Absorbent ℝ {y : hermitianSubspace V | (y : V) + e ∈ c} := by
  rw [absorbent_iff_forall_absorbs_singleton]; intro x
  obtain ⟨r₁, hr₁, h₁⟩ := hc.exists_add_smul_mem x.2
  obtain ⟨r₂, hr₂, h₂⟩ := hc.exists_add_smul_mem (show star (-(x : V)) = -(x : V) by
    rw [star_neg, x.2])
  refine Absorbs.of_norm ⟨max r₁ r₂, fun a ha ↦ Set.singleton_subset_iff.mpr ?_⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    subst h0; rw [norm_zero] at ha; linarith [lt_of_lt_of_le hr₁ (le_max_left r₁ r₂)]
  have hmem : a⁻¹ • (x : V) + e ∈ c := by
    rcases le_or_gt 0 a with ha0 | ha0
    · have hge : r₁ ≤ a := (le_max_left r₁ r₂).trans (by rwa [Real.norm_of_nonneg ha0] at ha)
      have hpos : 0 < a := lt_of_lt_of_le hr₁ hge
      exact (show a⁻¹ • ((x : V) + (r₁ : ℂ) • e) + (1 - r₁ / a) • e = a⁻¹ • (x : V) + e by
        rw [Complex.coe_smul, smul_add, smul_smul, div_eq_inv_mul, mul_comm]; module) ▸
        hc.add_mem (hc.smul_mem (inv_nonneg.mpr hpos.le) h₁)
          (hc.smul_mem (sub_nonneg.mpr ((div_le_one hpos).mpr hge)) hc.unit_mem)
    · have hge : r₂ ≤ -a :=
        (le_max_right r₁ r₂).trans (by rwa [Real.norm_eq_abs, abs_of_neg ha0] at ha)
      have hpos : 0 < -a := lt_of_lt_of_le hr₂ hge
      exact (show (-a)⁻¹ • (-(x : V) + (r₂ : ℂ) • e) + (1 - r₂ / (-a)) • e = a⁻¹ • (x : V) + e by
        rw [Complex.coe_smul, smul_add, smul_neg, inv_neg, neg_smul, neg_neg, smul_smul,
          div_eq_inv_mul, mul_comm, inv_neg]; module) ▸
        hc.add_mem (hc.smul_mem (inv_nonneg.mpr hpos.le) h₂)
          (hc.smul_mem (sub_nonneg.mpr ((div_le_one hpos).mpr hge)) hc.unit_mem)
  exact ⟨a⁻¹ • x, hmem, smul_inv_smul₀ ha_ne x⟩

/-- Equivalence between `IsUnitalCone e c` and absorbency of `c - {e}` in `hermitianSubspace V`. -/
theorem isUnitalCone_iff_absorbent [StarModule ℂ V] {e : V} {c : Set V} :
    IsUnitalCone e c ↔
      (c ⊆ {x : V | star x = x}) ∧ (∀ ⦃x y : V⦄, x ∈ c → y ∈ c → x + y ∈ c) ∧
      (∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃x : V⦄, x ∈ c → r • x ∈ c) ∧
      Absorbent ℝ {y : hermitianSubspace V | (y : V) + e ∈ c} := by
  refine ⟨fun hc ↦ ⟨hc.1, hc.2.1, hc.2.2.1, hc.absorbent_sub_unit⟩,
    fun ⟨hherm, hadd, hsmul, habs⟩ ↦ ⟨hherm, hadd, hsmul, fun x hx ↦ ?_⟩⟩
  obtain ⟨r, hr, hmem⟩ := (habs ⟨x, hx⟩).exists_pos
  obtain ⟨y, hy, hyx⟩ := Set.singleton_subset_iff.mp (hmem r (by rw [Real.norm_of_nonneg hr.le]))
  have hxy : x = r • (y : V) := (congrArg Subtype.val hyx).symm
  exact ⟨r, hr, by rw [hxy, Complex.coe_smul, ← smul_add]; exact hsmul hr.le hy⟩

end ScalarUnitalCones

/-! ### 2. Unital Quantum Cones and Algebraic (Archimedean) Closure -/

/-- Real submodule `M_n(V)_h` of Hermitian `n × n` matrices over a `*`-vector space `V`. -/
def hermitianMatrixSubmodule (V : Type*) [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) V) where
  carrier := {x : Matrix (Fin n) (Fin n) V | xᴴ = x}
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' {x y} hx hy := by change (x + y)ᴴ = x + y; rw [Matrix.conjTranspose_add, hx, hy]
  smul_mem' r x hx := by
    change (r • x)ᴴ = r • x; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul, star_trivial]
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ r • M i j) hx

section UnitalQuantumCones

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]

@[simp] theorem mem_hermitianMatrixSubmodule_iff [StarModule ℂ V] {n : ℕ}
    {x : Matrix (Fin n) (Fin n) V} : x ∈ hermitianMatrixSubmodule V n ↔ xᴴ = x := Iff.rfl

/-- A quantum cone `C` on `(V, e)` is a unital quantum cone if for every `n : ℕ` and every
Hermitian `x : Matrix (Fin n) (Fin n) V`, there exists `r > 0` with `x + r • e_n ∈ C n`. -/
def IsUnitalQuantumCone (e : V) (C : QuantumSet V) : Prop :=
  IsQuantumCone C ∧
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) V), xᴴ = x →
      ∃ r : ℝ, 0 < r ∧ x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) ∈ C n
/-- Algebraic (Archimedean) closure `C⁻ = ⋂_{r > 0} r • (C - {e})` of a quantum set `C`. -/
def algClosure (e : V) (C : QuantumSet V) : QuantumSet V :=
  fun n ↦ ⋂ (r : ℝ) (_ : 0 < r), (r •q (C -q QuantumSet.unitSet e)) n
/-- A quantum cone `C` is Archimedean (algebraically closed) if `C⁻ = C`. -/
def IsArchimedeanQuantumCone (e : V) (C : QuantumSet V) : Prop := algClosure e C = C

namespace IsUnitalQuantumCone
theorem isQuantumCone {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) :
    IsQuantumCone C := hC.1
theorem unit_mem_level {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) (n : ℕ) :
    Matrix.diagonal (fun _ : Fin n ↦ e) ∈ C n := by
  obtain ⟨r, hr, hmem⟩ := hC.2 n 0 Matrix.conjTranspose_zero
  rw [zero_add] at hmem
  exact (show r⁻¹ • ((r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) =
    Matrix.diagonal (fun _ : Fin n ↦ e) by
      ext i j; simp [Matrix.smul_apply, Complex.coe_smul, inv_smul_smul₀ hr.ne']) ▸
    hC.1.smul_mem (inv_nonneg.mpr hr.le) hmem
theorem unitSet_subset {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) :
    QuantumSet.unitSet e ⊆q C := fun n _ hx ↦
  (show _ = Matrix.diagonal (fun _ : Fin n ↦ e) from hx) ▸ hC.unit_mem_level n
theorem star_unit {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) : star e = e := by
  simpa [Matrix.conjTranspose_apply] using
    congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) (hC.1.hermitian (hC.unit_mem_level 1))
theorem isQuantumStarCone {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) :
    IsQuantumStarCone C := by
  rw [isQuantumStarCone_iff]
  refine ⟨hC.1, fun n x hx ↦ ?_⟩
  obtain ⟨r, hr, hmem⟩ := hC.2 n x hx
  exact ⟨x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e), hmem,
    (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e),
    (show r • Matrix.diagonal (fun _ : Fin n ↦ e) = (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)
      by ext i j; simp [Complex.coe_smul]) ▸ hC.1.smul_mem hr.le (hC.unit_mem_level n), by abel⟩
theorem isUnitalCone_levelOneSlice {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C) :
    IsUnitalCone e (levelOneSlice C) := by
  refine ⟨fun v hv ↦ ?_, fun x y hx hy ↦ hC.1.add_mem hx hy, fun r hr x hx ↦ hC.1.smul_mem hr hx,
    fun x hx ↦ ?_⟩
  · simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) (hC.1.hermitian hv)
  · obtain ⟨r, hr, hmem⟩ := hC.2 1 (Matrix.of fun _ _ ↦ x) (by
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.conjTranspose_apply] using hx)
    exact ⟨r, hr, (mem_levelOneSlice_iff _ _).mpr ((show Matrix.of (fun _ _ : Fin 1 ↦ x) +
      (r : ℂ) • Matrix.diagonal (fun _ : Fin 1 ↦ e) =
      Matrix.of (fun _ _ : Fin 1 ↦ x + (r : ℂ) • e) by ext i j; fin_cases i; fin_cases j; simp) ▸
        hmem)⟩
theorem isAbsorbent_sub_unitSet {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C)
    (n : ℕ) {x : Matrix (Fin n) (Fin n) V} (hx : xᴴ = x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, r ≤ t → (t⁻¹ : ℂ) • x ∈ (C -q QuantumSet.unitSet e) n := by
  obtain ⟨r, hr, hmem⟩ := hC.2 n x hx
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hr ht
  let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
  have hpos : (t⁻¹ : ℂ) • x + e_n ∈ C n := by
    have hd : (t⁻¹ : ℂ) • x + e_n = t⁻¹ • (x + (r : ℂ) • e_n) + (1 - r / t) • e_n := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, ← Complex.ofReal_inv,
        Complex.coe_smul, smul_add, smul_smul, div_eq_inv_mul]
      rw [mul_comm t⁻¹ r]; module
    exact hd ▸ hC.1.add_mem (hC.1.smul_mem (inv_nonneg.mpr ht_pos.le) hmem)
      (hC.1.smul_mem (sub_nonneg.mpr ((div_le_one ht_pos).mpr ht)) (hC.unit_mem_level n))
  refine ⟨(t⁻¹ : ℂ) • x + e_n, hpos, -e_n, ?_, by abel⟩
  change -(-e_n) ∈ QuantumSet.unitSet e n; rw [neg_neg]; rfl
theorem absorbent_sub_unitSet [StarModule ℂ V] {e : V} {C : QuantumSet V}
    (hC : IsUnitalQuantumCone e C) (n : ℕ) :
    Absorbent ℝ {x : hermitianMatrixSubmodule V n |
      (x : Matrix (Fin n) (Fin n) V) ∈ (C -q QuantumSet.unitSet e) n} := by
  rw [absorbent_iff_forall_absorbs_singleton]; intro x
  obtain ⟨r₁, hr₁, h₁⟩ := hC.isAbsorbent_sub_unitSet n x.2
  obtain ⟨r₂, hr₂, h₂⟩ := hC.isAbsorbent_sub_unitSet n (show (-x.1)ᴴ = -x.1 by
    rw [Matrix.conjTranspose_neg, x.2])
  refine Absorbs.of_norm ⟨max r₁ r₂, fun a ha ↦ Set.singleton_subset_iff.mpr ?_⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    subst h0; rw [norm_zero] at ha; linarith [lt_of_lt_of_le hr₁ (le_max_left r₁ r₂)]
  have hmem : (a⁻¹ : ℝ) • x.1 ∈ (C -q QuantumSet.unitSet e) n := by
    rcases le_or_gt 0 a with ha0 | ha0
    · exact (show (a : ℂ)⁻¹ • x.1 = a⁻¹ • x.1 by
        ext i j; simp only [Matrix.smul_apply, ← Complex.ofReal_inv, Complex.coe_smul]) ▸
        h₁ a ((le_max_left r₁ r₂).trans (by rwa [Real.norm_of_nonneg ha0] at ha))
    · exact (show ((-a : ℝ) : ℂ)⁻¹ • (-x.1) = a⁻¹ • x.1 by
        ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, ← Complex.ofReal_inv,
          Complex.coe_smul, inv_neg, neg_smul, smul_neg, neg_neg]) ▸
        h₂ (-a) ((le_max_right r₁ r₂).trans (by rwa [Real.norm_eq_abs, abs_of_neg ha0] at ha))
  exact ⟨a⁻¹ • x, hmem, smul_inv_smul₀ ha_ne x⟩
theorem mono {e : V} {C D : QuantumSet V} (hC : IsUnitalQuantumCone e C)
    (hD : IsQuantumCone D) (hsub : C ⊆q D) : IsUnitalQuantumCone e D :=
  ⟨hD, fun n x hx ↦ let ⟨r, hr, hmem⟩ := hC.2 n x hx; ⟨r, hr, hsub n hmem⟩⟩
end IsUnitalQuantumCone

private lemma exists_add_smul_of_absorbent [StarModule ℂ V] {e : V} {C : QuantumSet V}
    (hC : IsQuantumCone C) {n : ℕ}
    (habs : Absorbent ℝ {x : hermitianMatrixSubmodule V n |
      (x : Matrix (Fin n) (Fin n) V) ∈ (C -q QuantumSet.unitSet e) n})
    {x : Matrix (Fin n) (Fin n) V} (hx : xᴴ = x) :
    ∃ r : ℝ, 0 < r ∧ x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) ∈ C n := by
  obtain ⟨r, hr, hmem⟩ := (habs ⟨x, hx⟩).exists_pos
  obtain ⟨y, ⟨a, ha, w, hw, hy_eq⟩, hyx⟩ :=
    Set.singleton_subset_iff.mp (hmem r (by rw [Real.norm_of_nonneg hr.le]))
  have hw_eq : w = -Matrix.diagonal (fun _ : Fin n ↦ e) := by
    simpa using congrArg Neg.neg (show -w = Matrix.diagonal (fun _ : Fin n ↦ e) from hw)
  have hxy : x = r • y.1 := (congrArg Subtype.val hyx).symm
  have heq : x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) = r • a := by
    ext i j
    have hyij := congrArg (fun M : Matrix (Fin n) (Fin n) V ↦ M i j) hy_eq
    have hxyij := congrArg (fun M : Matrix (Fin n) (Fin n) V ↦ M i j) hxy
    simp only [Matrix.add_apply, Matrix.smul_apply, hw_eq, Matrix.neg_apply,
      Complex.coe_smul] at hyij hxyij ⊢
    rw [hxyij, hyij, smul_add, smul_neg, neg_add_cancel_right]
  exact ⟨r, hr, heq ▸ hC.smul_mem hr.le ha⟩

/-- A quantum cone `C` is unital iff `C n - {e_n}` is absorbent in `M_n(V)_h` for every `n`. -/
theorem isUnitalQuantumCone_iff_absorbent [StarModule ℂ V] {e : V} {C : QuantumSet V} :
    IsUnitalQuantumCone e C ↔
      IsQuantumCone C ∧ ∀ n : ℕ,
        Absorbent ℝ {x : hermitianMatrixSubmodule V n |
          (x : Matrix (Fin n) (Fin n) V) ∈ (C -q QuantumSet.unitSet e) n} :=
  ⟨fun hC ↦ ⟨hC.1, hC.absorbent_sub_unitSet⟩,
   fun ⟨hC, habs⟩ ↦ ⟨hC, fun n _ hx ↦ exists_add_smul_of_absorbent hC (habs n) hx⟩⟩

theorem mem_algClosure_iff {e : V} {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ}
    {x : Matrix (Fin n) (Fin n) V} :
    x ∈ algClosure e C n ↔
      ∀ r : ℝ, 0 < r → x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) ∈ C n := by
  simp only [algClosure, Set.mem_iInter]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨z, ⟨a, ha, w, hw, rfl⟩, rfl⟩ := h r hr
    have hw_eq : w = -Matrix.diagonal (fun _ : Fin n ↦ e) := by
      simpa using congrArg Neg.neg (show -w = Matrix.diagonal (fun _ : Fin n ↦ e) from hw)
    exact (show r • (a + w) + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) = r • a by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, hw_eq, Matrix.neg_apply,
        Complex.coe_smul, smul_add, smul_neg, neg_add_cancel_right]) ▸ hC.smul_mem hr.le ha
  · let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
    refine ⟨r⁻¹ • (x + (r : ℂ) • e_n) + (-e_n),
      ⟨r⁻¹ • (x + (r : ℂ) • e_n), hC.smul_mem (inv_nonneg.mpr hr.le) (h r hr), -e_n, ?_, rfl⟩, ?_⟩
    · change -(-e_n) ∈ QuantumSet.unitSet e n; rw [neg_neg]; rfl
    · ext i j; simp [Complex.coe_smul, smul_add, smul_inv_smul₀ hr.ne']

theorem subset_algClosure {e : V} {C : QuantumSet V} (hC : IsQuantumCone C)
    (he : QuantumSet.unitSet e ⊆q C) : C ⊆q algClosure e C := fun n x hx ↦
  (mem_algClosure_iff hC).mpr fun r hr ↦
    (show r • Matrix.diagonal (fun _ : Fin n ↦ e) = (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)
      by ext i j; simp [Complex.coe_smul]) ▸ hC.add_mem hx (hC.smul_mem hr.le (he n rfl))

/-- The algebraic closure `C⁻` is contained in any vector-topology closure of `C`. -/
theorem algClosure_subset_closure [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℂ V]
    {e : V} {C : QuantumSet V} (hC : IsQuantumCone C) : algClosure e C ⊆q C.closure := by
  intro n x hx; rw [mem_algClosure_iff hC] at hx
  let f : ℝ → Matrix (Fin n) (Fin n) V := fun r ↦ x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)
  have hcont : Continuous f := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    (show f 0 = x by simp [f]) ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun r hr ↦ hx r hr)

theorem isArchimedeanQuantumCone_of_isClosed {W : Type*} [AddCommGroup W] [Module ℂ W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {e : V} {C : QuantumSet V} (hC : IsQuantumCone C)
    (he : QuantumSet.unitSet e ⊆q C)
    (hclosed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n)) :
    IsArchimedeanQuantumCone e C := by
  refine QuantumSet.subset_antisymm ?_ (subset_algClosure hC he)
  let tV : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
  have hsub : algClosure e C ⊆q @QuantumSet.closure V tV C :=
    @algClosure_subset_closure V _ _ _ tV (inferInstanceAs (ContinuousAdd (WeakBilin pair)))
      (inferInstanceAs (ContinuousSMul ℂ (WeakBilin pair))) e C hC
  intro n x hx
  have hcl : (x : Matrix (Fin n) (Fin n) (WeakBilin pair)) ∈
      _root_.closure (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n) := hsub n hx
  rwa [(hclosed n).closure_eq] at hcl

end UnitalQuantumCones

/-! ### 3. Lemma `\label{lemPTT}` (Paulsen–Todorov–Tomforde Unitalization Lemma) -/

section LemmaPTT

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def matTensor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : V) :
    Matrix (Fin m) (Fin n) V := Matrix.of fun i j ↦ A i j • v
private lemma opBimodule_diagonal {p m q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ) (v : V)
    (β : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.opBimodule α (Matrix.diagonal fun _ : Fin m ↦ v) β = matTensor (α * β) v := by
  ext i j
  simp only [Matrix.opBimodule_apply, matTensor, Matrix.of_apply, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Matrix.diagonal, Ne.symm hl]) (by simp)]; simp

variable [StarAddMonoid V]

/-- If `v ∈ levelOneSlice C` for a quantum cone `C`, then `v^{\oplus n} ∈ C n` for all `n`. -/
theorem diagonal_mem_of_levelOneSlice {C : QuantumSet V} (hC : IsQuantumCone C) {v : V}
    (hv : v ∈ levelOneSlice C) (n : ℕ) : Matrix.diagonal (fun _ : Fin n ↦ v) ∈ C n := by
  have hdiag : Matrix.diagonal (fun _ : Fin n ↦ v) =
      ∑ k : Fin n, Matrix.opBimodule (Matrix.single (0 : Fin 1) k (1 : ℂ))ᴴ
        (Matrix.of fun _ _ ↦ v) (Matrix.single (0 : Fin 1) k (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.opBimodule_apply, Matrix.conjTranspose_single, star_one,
      Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.single_apply, Matrix.diagonal]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    · simp only [hij, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k _ ↦ by by_cases hik : k = i <;> simp [hik, hij]).symm
  exact hdiag ▸ hC.sum_mem ⟨1, Matrix.of fun _ _ ↦ v, hv⟩ Finset.univ fun k _ ↦
    hC.opBimodule_mem (Matrix.single (0 : Fin 1) k (1 : ℂ)) hv

private lemma posSemidef_matTensor_mem {C : QuantumSet V} (hC : IsQuantumCone C) {v : V}
    (hv : v ∈ levelOneSlice C) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    matTensor A v ∈ C n := by
  let B := CFC.sqrt A
  have hBB : Bᴴ * B = A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  exact (by rw [opBimodule_diagonal, hBB] :
    Matrix.opBimodule Bᴴ (Matrix.diagonal fun _ : Fin n ↦ v) B = matTensor A v) ▸
      hC.opBimodule_mem B (diagonal_mem_of_levelOneSlice hC hv n)

private lemma hermitian_add_smul_one_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (A + ((Matrix.l2OpNorm A + 1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  set r : ℝ := Matrix.l2OpNorm A + 1; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.add (Matrix.isHermitian_one.smul (Complex.conj_ofReal r)), fun ξ ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ξ; let T := Matrix.toEuclideanRectCLM A
  have hinner : star ξ ⬝ᵥ (A *ᵥ ξ) = inner ℂ v (T v) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (ξ i) * (A *ᵥ ξ) i = (A *ᵥ ξ) i * star (ξ i); ring
  have hnorm_le : ‖star ξ ⬝ᵥ (A *ᵥ ξ)‖ ≤ Matrix.l2OpNorm A * ‖v‖ ^ 2 := by
    rw [hinner, Matrix.l2OpNorm_def, sq]
    calc ‖inner ℂ v (T v)‖ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ = ‖T‖ * (‖v‖ * ‖v‖) := by ring
  have hnorm_sq : star ξ ⬝ᵥ (((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ξ) =
      ((r * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]; push_cast; congr 1
    simp only [dotProduct, Pi.star_apply, v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  rw [Matrix.add_mulVec, dotProduct_add, hnorm_sq, Complex.nonneg_iff]
  refine ⟨?_, by simp only [Complex.add_im, Complex.ofReal_im, add_zero]
                 exact (hA.im_star_dotProduct_mulVec_self ξ).symm⟩
  simp only [Complex.add_re, Complex.ofReal_re]
  have hre : -(Matrix.l2OpNorm A * ‖v‖ ^ 2) ≤ (star ξ ⬝ᵥ (A *ᵥ ξ)).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_le)).1]
  linarith [mul_le_mul_of_nonneg_right (show Matrix.l2OpNorm A ≤ r by linarith) (sq_nonneg ‖v‖)]

private lemma hermitian_matrix_eq_sum_matTensor [StarModule ℂ V] {n : ℕ}
    {x : Matrix (Fin n) (Fin n) V} (hx : xᴴ = x) :
    x = ∑ i : Fin n, ∑ j : Fin n,
      (matTensor ((2 : ℂ)⁻¹ • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)))
          (realPart (x i j)) +
       matTensor ((2 : ℂ)⁻¹ • (Complex.I • (Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ))))
          (imaginaryPart (x i j))) := by
  ext a b
  have hxba : x b a = star (x a b) := by
    simpa [Matrix.conjTranspose_apply] using
      (congrArg (fun M : Matrix (Fin n) (Fin n) V ↦ M b a) hx).symm
  have hs1 : ∀ (f : Fin n → Fin n → V),
      ∑ i : Fin n, ∑ j : Fin n, (if i = a ∧ j = b then (1 : ℂ) else 0) • f i j = f a b := fun f ↦ by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  have hs2 : ∀ (f : Fin n → Fin n → V),
      ∑ i : Fin n, ∑ j : Fin n, (if j = a ∧ i = b then (1 : ℂ) else 0) • f i j = f b a := fun f ↦ by
    rw [Finset.sum_eq_single b (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  simp only [Matrix.sum_apply, Matrix.add_apply, matTensor, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, mul_smul]
  simp_rw [Finset.sum_add_distrib, ← Finset.smul_sum, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs1 (fun i j ↦ realPart (x i j)), hs2 (fun i j ↦ realPart (x i j)),
    hs1 (fun i j ↦ imaginaryPart (x i j)), hs2 (fun i j ↦ imaginaryPart (x i j)),
    hxba, realPart_star, imaginaryPart_star, sub_neg_eq_add, ← two_smul ℂ, ← two_smul ℂ,
    smul_comm Complex.I (2 : ℂ), smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul, one_smul, realPart_add_I_smul_imaginaryPart]

private lemma isUnitalQuantumCone_of_unitalCone_subset [StarModule ℂ V] {e : V} {c : Set V}
    {C : QuantumSet V} (hC : IsQuantumCone C) (hc : IsUnitalCone e c) (hsub : c ⊆ levelOneSlice C) :
    IsUnitalQuantumCone e C := by
  refine ⟨hC, fun n x hx ↦ ?_⟩
  let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
  have he_n : e_n ∈ C n := diagonal_mem_of_levelOneSlice hC (hsub hc.unit_mem) n
  have hadd_ex : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) V},
      (∃ r : ℝ, 0 < r ∧ M₁ + (r : ℂ) • e_n ∈ C n) →
      (∃ r : ℝ, 0 < r ∧ M₂ + (r : ℂ) • e_n ∈ C n) →
      ∃ r : ℝ, 0 < r ∧ (M₁ + M₂) + (r : ℂ) • e_n ∈ C n :=
    fun {M₁ M₂} ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ ↦
      ⟨r₁ + r₂, add_pos hr₁ hr₂, (show (M₁ + (r₁ : ℂ) • e_n) + (M₂ + (r₂ : ℂ) • e_n) =
        (M₁ + M₂) + ((r₁ + r₂ : ℝ) : ℂ) • e_n by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.ofReal_add, add_smul]
          abel) ▸ hC.add_mem h₁ h₂⟩
  have hneg_psd : ∀ {A : Matrix (Fin n) (Fin n) ℂ} {v : V}, A.PosSemidef → v ∈ c →
      ∃ r : ℝ, 0 < r ∧ -matTensor A v + (r : ℂ) • e_n ∈ C n := fun {A v} hA hv ↦ by
    set r : ℝ := Matrix.l2OpNorm A + 1
    have hr : 0 < r := add_pos_of_nonneg_of_pos (Matrix.l2OpNorm_nonneg A) zero_lt_one
    have hnegA : (-A + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      have h := hermitian_add_smul_one_posSemidef hA.isHermitian.neg
      rwa [Matrix.l2OpNorm_neg] at h
    obtain ⟨s, hs, hsv⟩ := hc.exists_add_smul_mem
      (show star (-v) = -v by rw [star_neg, hc.star_eq hv])
    have hd : -matTensor A v + ((r * s : ℝ) : ℂ) • e_n =
        matTensor (-A + (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) v +
        r • matTensor (1 : Matrix (Fin n) (Fin n) ℂ) (-v + (s : ℂ) • e) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [matTensor, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_smul, add_smul,
          neg_smul, Complex.coe_smul, Complex.real_smul, mul_one, smul_add, smul_neg, e_n,
          smul_smul]; abel
      · simp [matTensor, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, e_n]
    exact ⟨r * s, mul_pos hr hs, hd ▸ hC.add_mem (posSemidef_matTensor_mem hC (hsub hv) hnegA)
      (hC.smul_mem hr.le (posSemidef_matTensor_mem hC (hsub hsv) Matrix.PosSemidef.one))⟩
  have htensor : ∀ {A : Matrix (Fin n) (Fin n) ℂ} {v : V}, A.IsHermitian → star v = v →
      ∃ r : ℝ, 0 < r ∧ matTensor A v + (r : ℂ) • e_n ∈ C n := fun {A v} hA hv ↦ by
    set rA : ℝ := Matrix.l2OpNorm A + 1
    have hrA : 0 < rA := add_pos_of_nonneg_of_pos (Matrix.l2OpNorm_nonneg A) zero_lt_one
    let A₁ : Matrix (Fin n) (Fin n) ℂ := A + (rA : ℂ) • 1
    let A₂ : Matrix (Fin n) (Fin n) ℂ := (rA : ℂ) • 1
    have hA₁ : A₁.PosSemidef := hermitian_add_smul_one_posSemidef hA
    have hA₂ : A₂.PosSemidef :=
      (show rA • (1 : Matrix (Fin n) (Fin n) ℂ) = A₂ by ext i j; simp [A₂, Complex.real_smul]) ▸
        Matrix.PosSemidef.one.smul hrA.le
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hc.sub_span_hermitian hv
    obtain ⟨r₁, hr₁, h₁⟩ := hneg_psd hA₁ hv₂; obtain ⟨r₂, hr₂, h₂⟩ := hneg_psd hA₂ hv₁
    have hd : matTensor A (v₁ - v₂) + ((r₁ + r₂ : ℝ) : ℂ) • e_n =
        (matTensor A₁ v₁ + matTensor A₂ v₂) +
        ((-matTensor A₁ v₂ + (r₁ : ℂ) • e_n) + (-matTensor A₂ v₁ + (r₂ : ℂ) • e_n)) := by
      ext i j; simp only [matTensor, A₁, A₂, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.of_apply, add_smul, smul_sub, Complex.ofReal_add]; abel
    exact ⟨r₁ + r₂, add_pos hr₁ hr₂, hd ▸ hC.add_mem
      (hC.add_mem (posSemidef_matTensor_mem hC (hsub hv₁) hA₁)
        (posSemidef_matTensor_mem hC (hsub hv₂) hA₂)) (hC.add_mem h₁ h₂)⟩
  have hsum_abs : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) V),
      (∀ i ∈ s, ∃ r : ℝ, 0 < r ∧ f i + (r : ℂ) • e_n ∈ C n) →
      ∃ r : ℝ, 0 < r ∧ (∑ i ∈ s, f i) + (r : ℂ) • e_n ∈ C n := fun {ι} s f hf ↦ by
    have := Classical.decEq ι; induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simpa using he_n⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd_ex (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  rw [hermitian_matrix_eq_sum_matTensor hx]
  refine hsum_abs Finset.univ _ fun i _ ↦ hsum_abs Finset.univ _ fun j _ ↦ hadd_ex
    (htensor ?_ (realPart_mem_hermitianSubspace (x i j)))
    (htensor ?_ (imaginaryPart_mem_hermitianSubspace (x i j)))
  · change ((2 : ℂ)⁻¹ • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_one, add_comm, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simp]
  · change ((2 : ℂ)⁻¹ • (Complex.I • (Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ))))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one,
      show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simp, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]

/-- **Lemma `\label{lemPTT}`** (Paulsen–Todorov–Tomforde unitalization lemma):
if `C` is a quantum cone on a `*`-vector space `V` and some matrix level `m > 0` is unital
(`C m - {e^{⊕ m}}` absorbs `M_m(V)_h`), then `C` is a unital quantum cone. -/
theorem lemPTT [StarModule ℂ V] {e : V} {C : QuantumSet V} (hC : IsQuantumCone C) {m : ℕ}
    (hm : 0 < m)
    (hCm : ∀ x : Matrix (Fin m) (Fin m) V, xᴴ = x →
      ∃ r : ℝ, 0 < r ∧ x + (r : ℂ) • Matrix.diagonal (fun _ : Fin m ↦ e) ∈ C m) :
    IsUnitalQuantumCone e C := by
  have hc : IsUnitalCone e (levelOneSlice C) := by
    refine ⟨fun v hv ↦ ?_, fun x y hx hy ↦ hC.add_mem hx hy, fun r hr x hx ↦ hC.smul_mem hr hx,
      fun x hx ↦ ?_⟩
    · simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) (hC.hermitian hv)
    · let xm : Matrix (Fin m) (Fin m) V := Matrix.diagonal fun _ : Fin m ↦ x
      obtain ⟨r, hr, hmem⟩ := hCm xm (by ext i j; by_cases h : i = j <;> simp [xm, h, hx, Ne.symm])
      let ε : Matrix (Fin m) (Fin 1) ℂ := Matrix.single ⟨0, hm⟩ (0 : Fin 1) (1 : ℂ)
      have hval : Matrix.opBimodule εᴴ (xm + (r : ℂ) • Matrix.diagonal (fun _ : Fin m ↦ e)) ε =
          Matrix.of fun (_ _ : Fin 1) ↦ x + (r : ℂ) • e := by
        rw [show εᴴ = Matrix.single (0 : Fin 1) ⟨0, hm⟩ (1 : ℂ) by
          simp [ε, Matrix.conjTranspose_single], Matrix.opBimodule_single_extract]
        ext i j; fin_cases i; fin_cases j; simp [xm]
      exact ⟨r, hr, (mem_levelOneSlice_iff _ _).mpr (hval ▸ hC.opBimodule_mem ε hmem)⟩
  exact isUnitalQuantumCone_of_unitalCone_subset hC hc subset_rfl

/-- Absorbency-form version of Lemma `\label{lemPTT}`. -/
theorem lemPTT_of_absorbent [StarModule ℂ V] {e : V} {C : QuantumSet V} (hC : IsQuantumCone C)
    {m : ℕ} (hm : 0 < m)
    (habs : Absorbent ℝ {x : hermitianMatrixSubmodule V m |
      (x : Matrix (Fin m) (Fin m) V) ∈ (C -q QuantumSet.unitSet e) m}) :
    IsUnitalQuantumCone e C :=
  lemPTT hC hm fun _ hx ↦ exists_add_smul_of_absorbent hC habs hx

/-- **Corollary of Lemma `\label{lemPTT}`**: if `c` is a scalar unital cone in `V`, then
`c^c = quantumConeHull (levelOneQuantumSet c)` is a unital quantum cone. -/
theorem lemPTT_coneHull [StarModule ℂ V] {e : V} {c : Set V} (hc : IsUnitalCone e c) :
    IsUnitalQuantumCone e (quantumConeHull (levelOneQuantumSet c)) :=
  isUnitalQuantumCone_of_unitalCone_subset
    (isQuantumCone_quantumConeHull (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1))
    hc (levelOneQuantumSet_subset_iff.mp (subset_quantumConeHull (levelOneQuantumSet c)))

/-- The algebraic closure `C⁻` of a quantum cone containing `unitSet e` is again a quantum cone. -/
theorem isQuantumCone_algClosure {e : V} {C : QuantumSet V} (hC : IsQuantumCone C)
    (he : QuantumSet.unitSet e ⊆q C) : IsQuantumCone (algClosure e C) := by
  have he1 : e ∈ levelOneSlice C := (mem_levelOneSlice_iff _ _).mpr
    ((show Matrix.diagonal (fun _ : Fin 1 ↦ e) = Matrix.of (fun _ _ : Fin 1 ↦ e) by
      ext i j; fin_cases i; fin_cases j; simp) ▸ he 1 rfl)
  have he_star : star e = e := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) (hC.hermitian he1)
  refine ⟨fun n x hx ↦ ?_, fun {n} x y hx hy ↦ ?_, fun {m n} a x hx ↦ ?_⟩
  · have h1 := hC.hermitian ((mem_algClosure_iff hC).mp hx 1 zero_lt_one)
    have hdh : (Matrix.diagonal (fun _ : Fin n ↦ e))ᴴ = Matrix.diagonal (fun _ : Fin n ↦ e) := by
      ext i j; by_cases h : i = j
      · subst h; simp [he_star]
      · simp [h, Ne.symm h]
    exact add_right_cancel (by simpa [Matrix.conjTranspose_add, hdh] using h1 :
      xᴴ + Matrix.diagonal (fun _ : Fin n ↦ e) = x + Matrix.diagonal (fun _ : Fin n ↦ e))
  · rw [mem_algClosure_iff hC] at hx hy ⊢; intro r hr
    exact (show (x + ((r / 2 : ℝ) : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) +
        (y + ((r / 2 : ℝ) : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e)) =
        (x + y) + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply]
      rw [add_add_add_comm, ← add_smul, show ((r / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) = (r : ℂ) by
        push_cast; ring]) ▸ hC.add_mem (hx (r / 2) (half_pos hr)) (hy (r / 2) (half_pos hr))
  · rw [mem_algClosure_iff hC] at hx ⊢; intro r hr
    set M : ℝ := Matrix.l2OpNorm (aᴴ * a) + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Matrix.l2OpNorm_nonneg _) zero_lt_one
    have hpos : (-(aᴴ * a) + (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      have h := hermitian_add_smul_one_posSemidef (Matrix.isHermitian_conjTranspose_mul_self a).neg
      rwa [Matrix.l2OpNorm_neg] at h
    have heq : Matrix.opBimodule aᴴ (x + ((r / M : ℝ) : ℂ) •
          Matrix.diagonal (fun _ : Fin m ↦ e)) a +
        (r / M) • matTensor (-(aᴴ * a) + (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) e =
        Matrix.opBimodule aᴴ x a + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) := by
      rw [Matrix.opBimodule_add_mid, Matrix.opBimodule_smul_mid, opBimodule_diagonal]; ext i j
      simp only [matTensor, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.of_apply,
        add_smul, neg_smul, Complex.coe_smul, smul_add, smul_neg]
      by_cases hij : i = j
      · subst hij; have hmul : (r / M) * M = r := by field_simp [hM.ne']
        simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Complex.real_smul, mul_one,
          Complex.coe_smul, smul_smul, hmul]; abel
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    exact heq ▸ hC.add_mem (hC.opBimodule_mem a (hx (r / M) (div_pos hr hM)))
      (hC.smul_mem (div_pos hr hM).le (posSemidef_matTensor_mem hC he1 hpos))

end LemmaPTT

/-! ### 4. Matricial State Space `S(C)` and Theorem `\label{tUBP}` (Unital Bipolar Theorem) -/

section UnitSliceBasic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def finOneProdEquiv (n : ℕ) : Fin n ≃ Fin 1 × Fin n :=
  ⟨fun i ↦ (0, i), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨a, _⟩ ↦ by fin_cases a; rfl⟩

/-- The matricial state slice `M(W)_e = {y ∈ M(W) | ⟪e, y⟫ = I}`. -/
def unitSlice (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) : QuantumSet W :=
  fun n ↦ {y : Matrix (Fin n) (Fin n) W |
    matrixPairingProd pair (Matrix.of fun (_ _ : Fin 1) ↦ e) y =
      (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ)}

@[simp] theorem mem_unitSlice_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) {n : ℕ}
    (y : Matrix (Fin n) (Fin n) W) :
    y ∈ unitSlice pair e n ↔ ∀ i j : Fin n, pair e (y i j) = if i = j then 1 else 0 := by
  change matrixPairingProd pair (Matrix.of fun (_ _ : Fin 1) ↦ e) y =
    (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ) ↔ _
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa [matrixPairingProd_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ ↦ M (0, i) (0, j)) h
  · ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
    simpa [matrixPairingProd_apply, Matrix.one_apply] using h i j

theorem isMatrixAdditive_unitSlice (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) :
    (unitSlice pair e).IsMatrixAdditive := by
  intro m n y₁ y₂ hy₁ hy₂; rw [mem_unitSlice_iff] at hy₁ hy₂ ⊢; intro i j
  refine Fin.addCases
    (fun i₁ ↦ Fin.addCases
      (fun j₁ ↦ by rw [Matrix.finBlockDiag_castAdd_castAdd, hy₁ i₁ j₁]; simp [Fin.castAdd_inj])
      (fun j₂ ↦ by rw [Matrix.finBlockDiag_castAdd_natAdd, map_zero]
                   simp [show Fin.castAdd n i₁ ≠ Fin.natAdd m j₂ by simp [Fin.ext_iff]; omega]) j)
    (fun i₂ ↦ Fin.addCases
      (fun j₁ ↦ by rw [Matrix.finBlockDiag_natAdd_castAdd, map_zero]
                   simp [show Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ by simp [Fin.ext_iff]; omega])
      (fun j₂ ↦ by rw [Matrix.finBlockDiag_natAdd_natAdd, hy₂ i₂ j₂]; simp [Fin.natAdd_inj]) j) i

theorem isClosed_unitSlice (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair.flip)) (unitSlice pair e n) :=
  isClosed_singleton.preimage <| continuous_pi fun ⟨_, i⟩ ↦ continuous_pi fun ⟨_, j⟩ ↦
    (WeakBilin.eval_continuous pair.flip e).comp ((continuous_apply j).comp (continuous_apply i))

private lemma posSemidef_matrixPairingProd_flip_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) V) (y : Matrix (Fin n) (Fin n) W) :
    (matrixPairingProd pair.flip y x).PosSemidef ↔ (matrixPairingProd pair x y).PosSemidef := by
  let e := Equiv.prodComm (Fin m) (Fin n)
  have hre : matrixPairingProd pair.flip y x =
      (matrixPairingProd pair x y).submatrix e.symm e.symm := by
    ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply, LinearMap.flip_apply, e]
  rw [hre, Matrix.posSemidef_submatrix_equiv]

end UnitSliceBasic

section UnitalBipolar

variable {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]

/-- The Hermitian matricial state slice `M(W)_{he} = M(W)_h ∩ M(W)_e`. -/
def hermUnitSlice (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) : QuantumSet W :=
  QuantumSet.hermitian W ∩q unitSlice pair e
/-- The matricial state space `S(C) = C^⊞ ∩ M(W)_e` of a quantum set `C` on `(V, e)`. -/
def matricialStateSpace (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (C : QuantumSet V) : QuantumSet W :=
  quantumPolar pair C ∩q unitSlice pair e

@[simp] theorem mem_hermUnitSlice_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) {n : ℕ}
    (y : Matrix (Fin n) (Fin n) W) :
    y ∈ hermUnitSlice pair e n ↔
      yᴴ = y ∧ ∀ i j : Fin n, pair e (y i j) = if i = j then 1 else 0 := by
  change y ∈ QuantumSet.hermitian W n ∧ y ∈ unitSlice pair e n ↔ _; rw [mem_unitSlice_iff]; rfl
@[simp] theorem mem_matricialStateSpace_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (C : QuantumSet V)
    {n : ℕ} (y : Matrix (Fin n) (Fin n) W) :
    y ∈ matricialStateSpace pair e C n ↔
      y ∈ quantumPolar pair C n ∧ ∀ i j : Fin n, pair e (y i j) = if i = j then 1 else 0 := by
  change y ∈ quantumPolar pair C n ∧ y ∈ unitSlice pair e n ↔ _; rw [mem_unitSlice_iff]
theorem matricialStateSpace_subset_hermUnitSlice (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V)
    (C : QuantumSet V) : matricialStateSpace pair e C ⊆q hermUnitSlice pair e :=
  fun _ _ ⟨hyP, hyU⟩ ↦ ⟨hyP.1, hyU⟩
theorem isMatrixAdditive_matricialStateSpace [StarModule ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V)
    (C : QuantumSet V) : (matricialStateSpace pair e C).IsMatrixAdditive := fun hy₁ hy₂ ↦
  ⟨(isQuantumCone_quantumPolar pair C).isMatrixAdditive hy₁.1 hy₂.1,
    isMatrixAdditive_unitSlice pair e hy₁.2 hy₂.2⟩
theorem isClosed_matricialStateSpace [StarAddMonoid V] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hp : IsDualStarPair pair) (hsep : pair.SeparatingRight) (e : V) (C : QuantumSet V) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair.flip))
      (matricialStateSpace pair e C n) :=
  (isClosed_quantumPolar pair hp hsep C n).inter (isClosed_unitSlice pair e n)

/-- **Theorem `\label{tUBP}` (Unital Bipolar Theorem)**:
Let `(V, W)` be a dual `*`-pair with a unital `*`-vector space `(V, e)`, and let `C` be a
`σ(V, W)`-closed unital quantum cone on `V`. Then `C = (C^⊞ ∩ M(W)_e)^⊞ = S(C)^⊞`. -/
theorem tUBP [StarAddMonoid V] [StarModule ℂ V] [StarModule ℂ W] {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hp : IsDualStarPair pair) {e : V} {C : QuantumSet V} (hC : IsUnitalQuantumCone e C)
    (hclosed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n)) :
    quantumPolar pair.flip (matricialStateSpace pair e C) = C := by
  refine QuantumSet.subset_antisymm ?_ (QuantumSet.subset_trans
    (subset_quantumBipolar pair hC.1.1) (quantumPolar_antitone pair.flip fun _ _ h ↦ h.1))
  let e₁ : Matrix (Fin 1) (Fin 1) V := Matrix.of fun _ _ ↦ e
  have he₁_mem : e₁ ∈ C 1 :=
    (show Matrix.diagonal (fun _ : Fin 1 ↦ e) = e₁ by
      ext i j; fin_cases i; fin_cases j; simp [e₁]) ▸ hC.unit_mem_level 1
  have hbipolar : quantumPolar pair.flip (quantumPolar pair C) = C :=
    t1_bipolar hp hC.1 hclosed ⟨1, e₁, he₁_mem⟩
  by_cases hneg : -e₁ ∈ C 1
  · have hC_eq : C = QuantumSet.hermitian V := by
      refine QuantumSet.subset_antisymm hC.1.1 fun n x hx ↦ ?_
      obtain ⟨r, hr, hmem⟩ := hC.2 n x hx
      have hne_mem : -e ∈ levelOneSlice C := (mem_levelOneSlice_iff _ _).mpr
        ((show -e₁ = Matrix.of (fun _ _ : Fin 1 ↦ -e) by ext i j; simp [e₁]) ▸ hneg)
      have hsimp : x + (r : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) +
          r • Matrix.diagonal (fun _ : Fin n ↦ -e) = x := by
        ext i j; by_cases h : i = j
        · subst h; simp [Complex.coe_smul]
        · simp [h]
      exact hsimp ▸ hC.1.add_mem hmem
        (hC.1.smul_mem hr.le (diagonal_mem_of_levelOneSlice hC.1 hne_mem n))
    rw [hC_eq]; exact (isQuantumCone_quantumPolar pair.flip _).1
  · have hB_psd : ∀ {n : ℕ} {z : Matrix (Fin n) (Fin n) W}, z ∈ quantumPolar pair C n →
        (Matrix.of fun i j ↦ pair e (z i j)).PosSemidef := fun {n} {z} hz ↦ by
      have hBeq : (Matrix.of fun i j ↦ pair e (z i j)) = (matrixPairingProd pair e₁ z).submatrix
          (finOneProdEquiv n) (finOneProdEquiv n) := by
        ext i j; simp [e₁, finOneProdEquiv, matrixPairingProd_apply]
      rw [hBeq, Matrix.posSemidef_submatrix_equiv]; exact hz.2 1 e₁ he₁_mem
    have hnot_bip : -e₁ ∉ quantumPolar pair.flip (quantumPolar pair C) 1 := by rwa [hbipolar]
    rw [mem_quantumPolar_iff] at hnot_bip; push Not at hnot_bip
    obtain ⟨k, z₀, hz₀, hnot_psd⟩ :=
      hnot_bip (by rw [Matrix.conjTranspose_neg, hC.1.hermitian he₁_mem])
    let B₀ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ pair e (z₀ i j)
    have hB₀_psd : B₀.PosSemidef := hB_psd hz₀
    have hex_v : ∃ v : Fin k → ℂ, 0 < (star v ⬝ᵥ (B₀ *ᵥ v)).re := by
      by_contra hall; push Not at hall
      refine hnot_psd ?_; rw [posSemidef_matrixPairingProd_flip_iff]
      have hmat : matrixPairingProd pair (-e₁) z₀ = (-B₀).submatrix
          (finOneProdEquiv k).symm (finOneProdEquiv k).symm := by
        ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b
        simp [B₀, e₁, finOneProdEquiv, matrixPairingProd_apply]
      rw [hmat, Matrix.posSemidef_submatrix_equiv, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hB₀_psd.isHermitian.neg, fun v ↦ ?_⟩
      have hv0 := Complex.nonneg_iff.mp (hB₀_psd.dotProduct_mulVec_nonneg v)
      rw [Matrix.neg_mulVec, dotProduct_neg, Complex.nonneg_iff]
      exact ⟨by simp; linarith [hall v], by simp [← hv0.2]⟩
    obtain ⟨v, hv_pos⟩ := hex_v
    set c₀ : ℝ := (star v ⬝ᵥ (B₀ *ᵥ v)).re
    have hv_eq : star v ⬝ᵥ (B₀ *ᵥ v) = (c₀ : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hB₀_psd.dotProduct_mulVec_nonneg v)).2.symm
    let Vcol : Matrix (Fin k) (Fin 1) ℂ := Matrix.of fun i _ ↦ ((Real.sqrt c₀)⁻¹ : ℂ) * v i
    let φmat : Matrix (Fin 1) (Fin 1) W := Matrix.opBimodule Vcolᴴ z₀ Vcol
    let φ : W := φmat 0 0
    have hφ_slice : φ ∈ levelOneSlice (quantumPolar pair C) := (mem_levelOneSlice_iff _ _).mpr
      ((show φmat = Matrix.of (fun _ _ : Fin 1 ↦ φ) by ext i j; fin_cases i; fin_cases j; rfl) ▸
        (isQuantumCone_quantumPolar pair C).opBimodule_mem Vcol hz₀)
    have hφ_unit : pair e φ = 1 := by
      have hpair : pair e φ =
          ((Real.sqrt c₀)⁻¹ : ℂ) * ((Real.sqrt c₀)⁻¹ : ℂ) * (star v ⬝ᵥ (B₀ *ᵥ v)) := by
        simp only [φ, φmat, Matrix.opBimodule_apply, Matrix.conjTranspose_apply, Vcol,
          Matrix.of_apply, map_sum, map_smul, smul_eq_mul, star_mul', Complex.star_def,
          map_inv₀, Complex.conj_ofReal, dotProduct, Matrix.mulVec, Pi.star_apply,
          B₀, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpair, hv_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne', Complex.ofReal_one]
    intro m x hx
    rw [← hbipolar, mem_quantumPolar_iff]
    refine ⟨hx.1, fun n z hz ↦ ?_⟩
    rw [posSemidef_matrixPairingProd_flip_iff]
    have hε_psd : ∀ ε : ℝ, 0 < ε → (matrixPairingProd pair x
        (z + (ε : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ φ))).PosSemidef := fun ε hε ↦ by
      let z_ε := z + (ε : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ φ)
      have hz_ε_mem : z_ε ∈ quantumPolar pair C n :=
        (isQuantumCone_quantumPolar pair C).add_mem hz
          ((show ε • Matrix.diagonal (fun _ : Fin n ↦ φ) =
            (ε : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ φ) by ext i j; simp [Complex.coe_smul]) ▸
          (isQuantumCone_quantumPolar pair C).smul_mem hε.le
            (diagonal_mem_of_levelOneSlice (isQuantumCone_quantumPolar pair C) hφ_slice n))
      let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ pair e (z i j)
      let B_ε : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ pair e (z_ε i j)
      have hB_ε_posDef : B_ε.PosDef := by
        have hBeq : B_ε = B + ε • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j; by_cases h : i = j
          · subst h; simp [B_ε, B, z_ε, hφ_unit, Complex.real_smul]
          · simp [B_ε, B, z_ε, h]
        exact hBeq ▸ Matrix.PosDef.posSemidef_add (hB_psd hz) (Matrix.PosDef.one.smul hε)
      let S := CFC.sqrt B_ε; let A := S⁻¹
      have hS_herm : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B_ε)).isHermitian
      have hSS : S * S = B_ε := CFC.sqrt_mul_sqrt_self B_ε hB_ε_posDef.posSemidef.nonneg
      have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
        (isUnit_of_mul_isUnit_left (hSS.symm ▸ hB_ε_posDef.isUnit))
      have hAS : A * S = 1 := Matrix.nonsing_inv_mul S hS_det
      have hSA : S * A = 1 := Matrix.mul_nonsing_inv S hS_det
      have hA_herm : A.IsHermitian := by
        change (S⁻¹)ᴴ = S⁻¹; rw [Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
      let y_ε := Matrix.opBimodule Aᴴ z_ε A
      have hy_ε_mem : y_ε ∈ matricialStateSpace pair e C n := by
        refine ⟨(isQuantumCone_quantumPolar pair C).opBimodule_mem A hz_ε_mem, ?_⟩
        rw [mem_unitSlice_iff]; intro i j
        have hpair_ij : pair e (y_ε i j) = (A * B_ε * A) i j := by
          simp only [y_ε, hA_herm.eq, Matrix.opBimodule_apply, map_sum, map_smul, smul_eq_mul,
            Matrix.mul_apply, B_ε, Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hpair_ij, ← hSS, ← Matrix.mul_assoc, hAS, Matrix.one_mul, hSA, Matrix.one_apply]
      let K := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) S
      let KA := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) A
      have hK_herm : Kᴴ = K := by
        ext ⟨i, s⟩ ⟨j, t⟩; by_cases hij : i = j
        · subst hij; simpa [K, Matrix.conjTranspose_apply] using
            congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M s t) hS_herm.eq
        · simp [K, hij, Ne.symm hij]
      have hconj_eq : Kᴴ * matrixPairingProd pair x y_ε * K = matrixPairingProd pair x z_ε := by
        rw [matrixPairingProd_opBimodule_right pair x Aᴴ z_ε A, hA_herm.eq, hK_herm]
        have hKL : K * KA = 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hSA, Matrix.one_kronecker_one]
        have hKR : KA * K = 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hAS, Matrix.one_kronecker_one]
        calc K * (KA * matrixPairingProd pair x z_ε * KA) * K
            = (K * KA) * matrixPairingProd pair x z_ε * (KA * K) := by simp only [Matrix.mul_assoc]
          _ = matrixPairingProd pair x z_ε := by rw [hKL, hKR, Matrix.one_mul, Matrix.mul_one]
      exact hconj_eq ▸ ((posSemidef_matrixPairingProd_flip_iff pair x y_ε).mp
        (hx.2 n y_ε hy_ε_mem)).conjTranspose_mul_mul_same K
    let f : ℝ → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      fun ε ↦ matrixPairingProd pair x (z + (ε : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ φ))
    have hcont : Continuous f := continuous_pi fun ⟨i, s⟩ ↦ continuous_pi fun ⟨j, t⟩ ↦ by
      have heq : (fun ε : ℝ ↦ f ε (i, s) (j, t)) = fun ε : ℝ ↦ pair (x i j) (z s t) +
          (ε : ℂ) * pair (x i j) (Matrix.diagonal (fun _ : Fin n ↦ φ) s t) := by
        funext ε; simp [f, matrixPairingProd_apply, map_add]
      rw [heq]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (matrixPairingProd pair x z)) :=
      (show f 0 = matrixPairingProd pair x z by simp [f]) ▸
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_psd ε hε)

end UnitalBipolar

/-! ### 5. Scalar State Space `S(c)`, Order `*`-Norm `‖·‖_e`, and `min`/`max` Quantizations -/

section StateSpaceDefs

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Scalar state space `S(c) = {σ : V →ₗ[ℂ] ℂ | σ e = 1 ∧ ∀ x ∈ c, 0 ≤ σ x}`. -/
def coneStateSpace (e : V) (c : Set V) : Set (V →ₗ[ℂ] ℂ) :=
  {σ : V →ₗ[ℂ] ℂ | σ e = 1 ∧ ∀ x ∈ c, 0 ≤ σ x}
/-- Paired scalar state space `{y : W | pair e y = 1 ∧ ∀ x ∈ c, 0 ≤ pair x y}`. -/
def pairedStateSpace (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) : Set W :=
  {y : W | pair e y = 1 ∧ ∀ x ∈ c, 0 ≤ pair x y}
/-- Order `*`-norm `‖x‖_e = sup_{σ ∈ S(c)} ‖σ x‖`. -/
def orderNorm (e : V) (c : Set V) (x : V) : ℝ :=
  sSup {r : ℝ | ∃ σ ∈ coneStateSpace e c, r = ‖σ x‖}
/-- Paired order `*`-norm `sup_{y ∈ S_pair(c)} ‖pair x y‖`. -/
def pairedOrderNorm (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) (x : V) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ pairedStateSpace pair e c, r = ‖pair x y‖}
/-- Order gauge `inf {r > 0 | -r e ≤ x ≤ r e}` on `(V, e, c)`. -/
def orderGauge (e : V) (c : Set V) (x : V) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ (r : ℂ) • e + x ∈ c ∧ (r : ℂ) • e - x ∈ c}

@[simp] theorem mem_coneStateSpace_iff (e : V) (c : Set V) (σ : V →ₗ[ℂ] ℂ) :
    σ ∈ coneStateSpace e c ↔ σ e = 1 ∧ ∀ x ∈ c, 0 ≤ σ x := Iff.rfl
@[simp] theorem mem_pairedStateSpace_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) (y : W) :
    y ∈ pairedStateSpace pair e c ↔ pair e y = 1 ∧ ∀ x ∈ c, 0 ≤ pair x y := Iff.rfl
theorem orderNorm_def (e : V) (c : Set V) (x : V) :
    orderNorm e c x = sSup {r : ℝ | ∃ σ ∈ coneStateSpace e c, r = ‖σ x‖} := rfl
theorem pairedOrderNorm_def (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) (x : V) :
    pairedOrderNorm pair e c x =
      sSup {r : ℝ | ∃ y ∈ pairedStateSpace pair e c, r = ‖pair x y‖} := rfl
theorem orderNorm_nonneg (e : V) (c : Set V) (x : V) : 0 ≤ orderNorm e c x :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
theorem orderNorm_zero (e : V) (c : Set V) : orderNorm e c 0 = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl) (orderNorm_nonneg e c 0)

end StateSpaceDefs

section StateSpaceTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]

/-- Every state `σ ∈ S(c)` of a unital cone `c` is `*`-preserving: `σ (star x) = star (σ x)`. -/
theorem coneStateSpace_map_star {e : V} {c : Set V} (hc : IsUnitalCone e c)
    {σ : V →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace e c) (x : V) : σ (star x) = star (σ x) := by
  have hherm : ∀ u : V, star u = u → (σ u).im = 0 := fun u hu ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hc.sub_span_hermitian hu
    simp [map_sub, (Complex.nonneg_iff.mp (hσ.2 a ha)).2.symm,
      (Complex.nonneg_iff.mp (hσ.2 b hb)).2.symm]
  have hre := hherm _ (realPart_mem_hermitianSubspace x)
  have him := hherm _ (imaginaryPart_mem_hermitianSubspace x)
  have hstar_x : star x = realPart x - Complex.I • imaginaryPart x := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
      mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace x),
      mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace x), neg_smul,
      ← sub_eq_add_neg]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [hstar_x, map_sub, map_add, map_smul, smul_eq_mul]; apply Complex.ext <;> simp [hre, him]

private lemma coneStateSpace_herm_im_and_norm {e : V} {c : Set V} (hc : IsUnitalCone e c)
    {σ : V →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace e c) {u : V} (hu : star u = u) :
    (σ u).im = 0 ∧ ‖σ u‖ = |(σ u).re| := by
  have him : (σ u).im = 0 := by
    have h := congrArg Complex.im (coneStateSpace_map_star hc hσ u)
    rw [hu, Complex.star_def, Complex.conj_im] at h; linarith
  refine ⟨him, ?_⟩
  conv_lhs => rw [show σ u = ((σ u).re : ℂ) from Complex.ext rfl him]
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem pairedStateSpace_star_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) (hsep : pair.SeparatingRight)
    {e : V} {c : Set V} (hc : IsUnitalCone e c) {y : W} (hy : y ∈ pairedStateSpace pair e c) :
    star y = y :=
  sub_eq_zero.mp (hsep (star y - y) fun x ↦ by
    rw [map_sub, sub_eq_zero, hp.pair_star_right x y,
      show pair (star x) y = star (pair x y) from
        coneStateSpace_map_star hc (σ := pair.flip y) hy x, star_star])

theorem bddAbove_coneStateSpace_norm {e : V} {c : Set V} (hc : IsUnitalCone e c) (x : V) :
    BddAbove {r : ℝ | ∃ σ ∈ coneStateSpace e c, r = ‖σ x‖} := by
  have hherm : ∀ u : V, star u = u → ∃ M : ℝ, ∀ σ ∈ coneStateSpace e c, ‖σ u‖ ≤ M := fun u hu ↦ by
    obtain ⟨r₁, _, h₁⟩ := hc.exists_add_smul_mem hu
    obtain ⟨r₂, _, h₂⟩ := hc.exists_add_smul_mem (show star (-u) = -u by rw [star_neg, hu])
    refine ⟨max r₁ r₂, fun σ hσ ↦ ?_⟩
    have h1 : 0 ≤ (σ u).re + r₁ := by
      simpa [map_add, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ h₁)).1
    have h2 : 0 ≤ -(σ u).re + r₂ := by
      simpa [map_add, map_neg, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ h₂)).1
    rw [(coneStateSpace_herm_im_and_norm hc hσ hu).2, abs_le]
    exact ⟨by linarith [le_max_left r₁ r₂], by linarith [le_max_right r₁ r₂]⟩
  obtain ⟨M₁, hM₁⟩ := hherm _ (realPart_mem_hermitianSubspace x)
  obtain ⟨M₂, hM₂⟩ := hherm _ (imaginaryPart_mem_hermitianSubspace x)
  refine ⟨M₁ + M₂, fun _ ⟨σ, hσ, hr⟩ ↦ hr ▸ ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [map_add, map_smul, smul_eq_mul]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add (hM₁ σ hσ) (hM₂ σ hσ))

theorem norm_apply_le_orderNorm {e : V} {c : Set V} (hc : IsUnitalCone e c)
    {σ : V →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace e c) (x : V) : ‖σ x‖ ≤ orderNorm e c x :=
  le_csSup (bddAbove_coneStateSpace_norm hc x) ⟨σ, hσ, rfl⟩
theorem orderNorm_add_le {e : V} {c : Set V} (hc : IsUnitalCone e c) (x y : V) :
    orderNorm e c (x + y) ≤ orderNorm e c x + orderNorm e c y :=
  Real.sSup_le (fun _ ⟨σ, hσ, hr⟩ ↦ hr ▸ by
    rw [map_add]; exact (norm_add_le _ _).trans
      (add_le_add (norm_apply_le_orderNorm hc hσ x) (norm_apply_le_orderNorm hc hσ y)))
    (add_nonneg (orderNorm_nonneg e c x) (orderNorm_nonneg e c y))
theorem orderNorm_smul {e : V} {c : Set V} (hc : IsUnitalCone e c) (a : ℂ) (x : V) :
    orderNorm e c (a • x) = ‖a‖ * orderNorm e c x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [orderNorm_zero]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine le_antisymm
      (Real.sSup_le (fun _ ⟨σ, hσ, hr⟩ ↦ hr ▸ by
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_orderNorm hc hσ x) ha_pos.le)
        (mul_nonneg ha_pos.le (orderNorm_nonneg e c x)))
      ((le_div_iff₀' ha_pos).mp <| Real.sSup_le (fun _ ⟨σ, hσ, hr⟩ ↦ hr ▸ by
        rw [le_div_iff₀' ha_pos, ← norm_smul, ← map_smul]
        exact norm_apply_le_orderNorm hc hσ (a • x))
        (div_nonneg (orderNorm_nonneg e c (a • x)) ha_pos.le))
theorem orderNorm_star {e : V} {c : Set V} (hc : IsUnitalCone e c) (x : V) :
    orderNorm e c (star x) = orderNorm e c x := by
  change sSup _ = sSup _; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun σ ↦ and_congr_right fun hσ ↦ by
    rw [coneStateSpace_map_star hc hσ x, norm_star]
/-- The order `*`-norm packaged as a complex `Seminorm ℂ V`. -/
def orderSeminorm {e : V} {c : Set V} (hc : IsUnitalCone e c) : Seminorm ℂ V where
  toFun := orderNorm e c
  map_zero' := orderNorm_zero e c
  add_le' := orderNorm_add_le hc
  neg' x := by simpa using orderNorm_smul hc (-1) x
  smul' := orderNorm_smul hc

private def upperOrderGauge (e : V) (c : Set V) (y : hermitianSubspace V) : ℝ :=
  sInf {r : ℝ | (r : ℂ) • e - (y : V) ∈ c}
omit [StarModule ℂ V] in
private lemma not_pos_smul_neg_unit {e : V} {c : Set V} (hc : IsUnitalCone e c) (hneg : -e ∉ c)
    {t : ℝ} (ht : 0 < t) (h : t • (-e) ∈ c) : False :=
  hneg (inv_smul_smul₀ ht.ne' (-e) ▸ hc.smul_mem (inv_nonneg.mpr ht.le) h)
private lemma upperOrderGauge_nonempty {e : V} {c : Set V} (hc : IsUnitalCone e c)
    (y : hermitianSubspace V) : {r : ℝ | (r : ℂ) • e - (y : V) ∈ c}.Nonempty :=
  let ⟨r, _, hm⟩ := hc.exists_add_smul_mem (show star (-(y : V)) = -(y : V) by rw [star_neg, y.2])
  ⟨r, by simpa [sub_eq_add_neg, add_comm] using hm⟩
private lemma upperOrderGauge_bddBelow {e : V} {c : Set V} (hc : IsUnitalCone e c)
    (hneg : -e ∉ c) (y : hermitianSubspace V) : BddBelow {r : ℝ | (r : ℂ) • e - (y : V) ∈ c} := by
  obtain ⟨s, _, hs⟩ := hc.exists_add_smul_mem y.2
  refine ⟨-s, fun r hr ↦ ?_⟩; by_contra hlt; push Not at hlt
  exact not_pos_smul_neg_unit hc hneg (by linarith)
    ((show ((r : ℂ) • e - (y : V)) + ((y : V) + (s : ℂ) • e) = (-(r + s)) • (-e) by
      rw [Complex.coe_smul, Complex.coe_smul, smul_neg, neg_smul, neg_neg, add_smul]; abel) ▸
      hc.add_mem hr hs)

private lemma exists_state_eq_upperOrderGauge {e : V} {c : Set V} (hc : IsUnitalCone e c)
    (hneg : -e ∉ c) (x : hermitianSubspace V) :
    ∃ σ ∈ coneStateSpace e c, (σ (x : V)).re = upperOrderGauge e c x := by
  let N := upperOrderGauge e c
  have hN_hom : ∀ t : ℝ, 0 < t → ∀ y : hermitianSubspace V, N (t • y) = t * N y := fun t ht y ↦ by
    have hset : {r : ℝ | (r : ℂ) • e - ((t • y : hermitianSubspace V) : V) ∈ c} =
        (fun s ↦ t * s) '' {s : ℝ | (s : ℂ) • e - (y : V) ∈ c} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, Submodule.coe_smul_of_tower]
      refine ⟨fun hr ↦ ⟨t⁻¹ * r, ?_, mul_inv_cancel_left₀ ht.ne' r⟩, fun ⟨s, hs, hr⟩ ↦ hr ▸ ?_⟩
      · exact (show t⁻¹ • ((r : ℂ) • e - t • (y : V)) = ((t⁻¹ * r : ℝ) : ℂ) • e - (y : V) by
          rw [smul_sub, Complex.coe_smul, Complex.coe_smul, smul_smul, smul_smul,
            inv_mul_cancel₀ ht.ne', one_smul]) ▸ hc.smul_mem (inv_nonneg.mpr ht.le) hr
      · exact (show t • ((s : ℂ) • e - (y : V)) = ((t * s : ℝ) : ℂ) • e - t • (y : V) by
          rw [smul_sub, Complex.coe_smul, Complex.coe_smul, smul_smul]) ▸ hc.smul_mem ht.le hs
    change sInf _ = t * sInf _; rw [hset]; exact (Real.sInf_smul_of_nonneg ht.le _).symm ▸ rfl
  have hN_add : ∀ y₁ y₂ : hermitianSubspace V, N (y₁ + y₂) ≤ N y₁ + N y₂ := fun y₁ y₂ ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨r₁, hr₁, h1⟩ := Real.lt_sInf_add_pos (upperOrderGauge_nonempty hc y₁) (half_pos hε)
      obtain ⟨r₂, hr₂, h2⟩ := Real.lt_sInf_add_pos (upperOrderGauge_nonempty hc y₂) (half_pos hε)
      change r₁ < N y₁ + ε / 2 at h1; change r₂ < N y₂ + ε / 2 at h2
      have hsum : ((r₁ + r₂ : ℝ) : ℂ) • e - ((y₁ + y₂ : hermitianSubspace V) : V) ∈ c :=
        Submodule.coe_add y₁ y₂ ▸ (show ((r₁ + r₂ : ℝ) : ℂ) • e - ((y₁ : V) + (y₂ : V)) =
          ((r₁ : ℂ) • e - (y₁ : V)) + ((r₂ : ℂ) • e - (y₂ : V)) by
            rw [Complex.ofReal_add, add_smul]; abel) ▸ hc.add_mem hr₁ hr₂
      have hle : N (y₁ + y₂) ≤ r₁ + r₂ := csInf_le (upperOrderGauge_bddBelow hc hneg (y₁ + y₂)) hsum
      linarith
  have hN_zero : N 0 = 0 := by have h2 := hN_hom 2 (by norm_num) 0; rw [smul_zero] at h2; linarith
  let f : hermitianSubspace V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x (N x) fun t ht ↦ by
    rcases smul_eq_zero.mp ht with rfl | rfl <;> simp [hN_zero]
  have hf_le : ∀ y : f.domain, f y ≤ N y.1 := fun y ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
    rw [show y = ⟨t • x, ht ▸ y.2⟩ from Subtype.ext ht.symm, LinearPMap.mkSpanSingleton'_apply]
    change t * N x ≤ N (t • x)
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have h1 := hN_add (t • x) ((-t) • x)
      rw [← add_smul, add_neg_cancel, zero_smul, hN_zero, hN_hom (-t) (neg_pos.mpr hlt) x] at h1
      linarith
    · simp [hN_zero]
    · rw [hN_hom t hgt x]
  obtain ⟨g, hgf, hgle⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hf_le
  have hgx : g x = N x := (hgf ⟨x, Submodule.mem_span_singleton_self x⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  let rH (v : V) : hermitianSubspace V := ⟨realPart v, realPart_mem_hermitianSubspace v⟩
  let iH (v : V) : hermitianSubspace V := ⟨imaginaryPart v, imaginaryPart_mem_hermitianSubspace v⟩
  let σ : V →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ (g (rH v) : ℂ) + Complex.I * (g (iH v) : ℂ)
      map_add' := fun v₁ v₂ ↦ by
        rw [show rH (v₁ + v₂) = rH v₁ + rH v₂ from Subtype.ext (map_add _ _ _),
          show iH (v₁ + v₂) = iH v₁ + iH v₂ from Subtype.ext (map_add _ _ _), map_add, map_add]
        push_cast; ring
      map_smul' := fun z v ↦ by
        have hzv : z • v = z.re • v + z.im • (Complex.I • v) := by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
        have hr : rH (z • v) = z.re • rH v - z.im • iH v := Subtype.ext <| by
          change realPart (z • v) = z.re • realPart v - z.im • imaginaryPart v
          rw [hzv, map_add, map_smul, map_smul, realPart_I_smul, smul_neg, sub_eq_add_neg]
        have hi : iH (z • v) = z.re • iH v + z.im • rH v := Subtype.ext <| by
          change imaginaryPart (z • v) = z.re • imaginaryPart v + z.im • realPart v
          rw [hzv, map_add, map_smul, map_smul, imaginaryPart_I_smul]
        rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul, RingHom.id_apply]; apply Complex.ext <;> simp }
  let eH : hermitianSubspace V := ⟨e, hc.star_unit⟩
  have hNe : N eH = 1 := le_antisymm
    (csInf_le (upperOrderGauge_bddBelow hc hneg eH) (by simpa [eH] using hc.zero_mem))
    (le_csInf (upperOrderGauge_nonempty hc eH) fun r hr ↦ by
      by_contra hlt; push Not at hlt; change (r : ℂ) • e - e ∈ c at hr
      exact not_pos_smul_neg_unit hc hneg (by linarith) ((show (r : ℂ) • e - e = (1 - r) • (-e) by
        rw [Complex.coe_smul, smul_neg, sub_smul, one_smul]; abel) ▸ hr))
  have hNnege : N (-eH) = -1 := le_antisymm
    (csInf_le (upperOrderGauge_bddBelow hc hneg (-eH))
      (by simpa [eH, show ((-1 : ℝ) : ℂ) • e - (-e) = 0 by simp] using hc.zero_mem))
    (le_csInf (upperOrderGauge_nonempty hc (-eH)) fun r hr ↦ by
      by_contra hlt; push Not at hlt; change (r : ℂ) • e - (-e) ∈ c at hr
      exact not_pos_smul_neg_unit hc hneg (by linarith)
        ((show (r : ℂ) • e - (-e) = (-(r + 1)) • (-e) by
          rw [Complex.coe_smul, smul_neg, neg_smul, neg_neg, add_smul, one_smul]; abel) ▸ hr))
  have hge : g eH = 1 := by
    have h1 : g eH ≤ 1 := hNe ▸ hgle eH
    have h2 : -g eH ≤ -1 := by simpa [map_neg, hNnege] using hgle (-eH)
    linarith
  have hσ_herm : ∀ u : hermitianSubspace V, σ (u : V) = (g u : ℂ) := fun u ↦ by
    change (g (rH u) : ℂ) + Complex.I * (g (iH u) : ℂ) = _
    rw [show rH u = u from Subtype.ext (realPart_of_star_eq u.2),
      show iH u = 0 from Subtype.ext (imaginaryPart_of_star_eq u.2), map_zero]; simp
  refine ⟨σ, ⟨by rw [show e = (eH : V) from rfl, hσ_herm eH, hge, Complex.ofReal_one],
    fun v hv ↦ ?_⟩, by rw [hσ_herm x, Complex.ofReal_re, hgx]⟩
  let vH : hermitianSubspace V := ⟨v, hc.star_eq hv⟩
  have hNneg : N (-vH) ≤ 0 :=
    csInf_le (upperOrderGauge_bddBelow hc hneg (-vH)) (by simpa [vH] using hv)
  have hgv : 0 ≤ g vH := by have := hgle (-vH); rw [map_neg] at this; linarith
  rw [show v = (vH : V) from rfl, hσ_herm vH, Complex.nonneg_iff]
  exact ⟨by simpa using hgv, by simp⟩

/-- **Paulsen–Tomforde order norm identity**: for every unital cone `c` on `(V, e)` and every
Hermitian element `x ∈ V_h`, `‖x‖_e = inf {r > 0 | -r e ≤ x ≤ r e}`. -/
theorem orderNorm_eq_orderGauge {e : V} {c : Set V} (hc : IsUnitalCone e c)
    {x : V} (hx : star x = x) : orderNorm e c x = orderGauge e c x := by
  by_cases hneg : -e ∈ c
  · have hSempty : coneStateSpace e c = ∅ := by
      ext σ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hσ; have h1 := Complex.nonneg_iff.mp (hσ.2 (-e) hneg)
      rw [map_neg, hσ.1] at h1; norm_num at h1
    have hc_all : ∀ u : V, star u = u → u ∈ c := fun u hu ↦ by
      obtain ⟨r, hr, hmem⟩ := hc.exists_add_smul_mem hu
      exact (show (u + (r : ℂ) • e) + r • (-e) = u by rw [Complex.coe_smul, smul_neg]; abel) ▸
        hc.add_mem hmem (hc.smul_mem hr.le hneg)
    have hset : {r : ℝ | 0 < r ∧ (r : ℂ) • e + x ∈ c ∧ (r : ℂ) • e - x ∈ c} = Set.Ioi 0 := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, hc_all _ (by simp [hc.star_unit, hx]),
        hc_all _ (by simp [hc.star_unit, hx])⟩⟩
    rw [show orderNorm e c x = 0 by simp [orderNorm, hSempty], orderGauge, hset, csInf_Ioi]
  · let xH : hermitianSubspace V := ⟨x, hx⟩
    let q1 := upperOrderGauge e c xH; let q2 := upperOrderGauge e c (-xH)
    have hshift : ∀ {u : V} {a b : ℝ}, (a : ℂ) • e + u ∈ c → a ≤ b → (b : ℂ) • e + u ∈ c :=
      fun {u a b} hmem hab ↦ (show ((a : ℂ) • e + u) + (b - a) • e = (b : ℂ) • e + u by
        rw [Complex.coe_smul, Complex.coe_smul, sub_smul]; abel) ▸
        hc.add_mem hmem (hc.smul_mem (sub_nonneg.mpr hab) hc.unit_mem)
    have hre_le2 : ∀ σ ∈ coneStateSpace e c, -(σ x).re ≤ q2 := fun σ hσ ↦
      le_csInf (upperOrderGauge_nonempty hc (-xH)) fun r hr ↦ by
        have h : 0 ≤ r + (σ x).re := by
          simpa [xH, sub_neg_eq_add, map_add, map_smul, hσ.1] using
            (Complex.nonneg_iff.mp (hσ.2 _ hr)).1
        linarith
    have hmax_nonneg : 0 ≤ max q1 q2 := by
      obtain ⟨σ, hσ, hre1⟩ := exists_state_eq_upperOrderGauge hc hneg xH
      change (σ x).re = q1 at hre1; linarith [hre_le2 σ hσ, le_max_left q1 q2, le_max_right q1 q2]
    have hgauge_eq : orderGauge e c x = max q1 q2 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (le_csInf ?_ fun r ⟨_, ha, hs⟩ ↦
          max_le (csInf_le (upperOrderGauge_bddBelow hc hneg xH) hs)
            (csInf_le (upperOrderGauge_bddBelow hc hneg (-xH))
              (by simpa [xH, sub_neg_eq_add] using ha)))
      · obtain ⟨r₁, hr₁, h1⟩ := Real.lt_sInf_add_pos (upperOrderGauge_nonempty hc xH) (half_pos hε)
        obtain ⟨r₂, hr₂, h2⟩ :=
          Real.lt_sInf_add_pos (upperOrderGauge_nonempty hc (-xH)) (half_pos hε)
        change r₁ < q1 + ε / 2 at h1; change r₂ < q2 + ε / 2 at h2
        exact csInf_le ⟨0, fun t ht ↦ ht.1.le⟩ ⟨by linarith,
          hshift (by simpa [xH, sub_neg_eq_add] using hr₂) (by linarith [le_max_right q1 q2]),
          (sub_eq_add_neg _ x).symm ▸
            hshift (by simpa [xH, sub_eq_add_neg] using hr₁) (by linarith [le_max_left q1 q2])⟩
      · obtain ⟨r₁, hr₁, h₁⟩ := hc.exists_add_smul_mem hx
        obtain ⟨r₂, hr₂, h₂⟩ := hc.exists_add_smul_mem (show star (-x) = -x by rw [star_neg, hx])
        exact ⟨max r₁ r₂, lt_of_lt_of_le hr₁ (le_max_left r₁ r₂),
          hshift (add_comm x _ ▸ h₁) (le_max_left r₁ r₂),
          (sub_eq_add_neg _ x).symm ▸ hshift (add_comm (-x) _ ▸ h₂) (le_max_right r₁ r₂)⟩
    rw [hgauge_eq]
    refine le_antisymm (Real.sSup_le ?_ hmax_nonneg) (max_le ?_ ?_)
    · rintro _ ⟨σ, hσ, rfl⟩
      have hle1 : (σ x).re ≤ q1 := le_csInf (upperOrderGauge_nonempty hc xH) fun t ht ↦ by
        have : 0 ≤ t - (σ x).re := by
          simpa [xH, map_sub, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ ht)).1
        linarith
      rw [(coneStateSpace_herm_im_and_norm hc hσ hx).2, abs_le]
      exact ⟨by linarith [hre_le2 σ hσ, le_max_right q1 q2], by linarith [le_max_left q1 q2]⟩
    · obtain ⟨σ₁, hσ₁, hre₁⟩ := exists_state_eq_upperOrderGauge hc hneg xH
      exact hre₁.symm.trans_le
        ((Complex.re_le_norm (σ₁ x)).trans (norm_apply_le_orderNorm hc hσ₁ x))
    · obtain ⟨σ₂, hσ₂, hre₂⟩ := exists_state_eq_upperOrderGauge hc hneg (-xH)
      exact hre₂.symm.trans_le ((Complex.re_le_norm _).trans
        (by rw [Submodule.coe_neg, map_neg, norm_neg]; exact norm_apply_le_orderNorm hc hσ₂ x))

/-- State-positivity characterization of the algebraic closure `c⁻` of a unital cone `c` with
`-e ∉ c`. -/
theorem mem_coneAlgClosure_iff_states {e : V} {c : Set V} (hc : IsUnitalCone e c) (hneg : -e ∉ c)
    {x : V} (hx : star x = x) :
    x ∈ coneAlgClosure e c ↔ ∀ σ ∈ coneStateSpace e c, 0 ≤ σ x := by
  rw [mem_coneAlgClosure_iff hc.2.2.1]
  refine ⟨fun h σ hσ ↦ Complex.nonneg_iff.mpr
    ⟨le_of_forall_pos_le_add fun ε hε ↦ by
        have : 0 ≤ (σ x).re + ε := by
          simpa [map_add, map_smul, hσ.1] using (Complex.nonneg_iff.mp (hσ.2 _ (h ε hε))).1
        linarith,
      (coneStateSpace_herm_im_and_norm hc hσ hx).1.symm⟩, fun h r hr ↦ ?_⟩
  let nxH : hermitianSubspace V := ⟨-x, by rw [mem_hermitianSubspace_iff, star_neg, hx]⟩
  obtain ⟨σ, hσ, hre⟩ := exists_state_eq_upperOrderGauge hc hneg nxH
  have hq_le : upperOrderGauge e c nxH ≤ 0 := by
    have hσx := (Complex.nonneg_iff.mp (h σ hσ)).1
    change (σ (-x)).re = upperOrderGauge e c nxH at hre
    rw [← hre, map_neg, Complex.neg_re]; linarith
  obtain ⟨t, ht, htlt⟩ := Real.lt_sInf_add_pos (upperOrderGauge_nonempty hc nxH) hr
  change t < upperOrderGauge e c nxH + r at htlt
  exact (show ((t : ℂ) • e - (-x)) + (r - t) • e = x + (r : ℂ) • e by
    rw [Complex.coe_smul, Complex.coe_smul, sub_smul, sub_neg_eq_add]; abel) ▸
    hc.add_mem ht (hc.smul_mem (by linarith) hc.unit_mem)

/-- For a separated, Archimedean, unital cone `c`, `‖x‖_e = 0 ↔ x = 0`. -/
theorem orderNorm_eq_zero_iff {e : V} {c : Set V} (hc : IsUnitalCone e c)
    (harch : IsArchimedeanCone e c) (hsep : IsSeparatedCone c) (x : V) :
    orderNorm e c x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ orderNorm_zero e c⟩
  by_cases hneg : -e ∈ c
  · have he0 : e = 0 := hsep.2 e hc.unit_mem hneg
    have hv0 : ∀ u : V, star u = u → u = 0 := fun u hu ↦ by
      obtain ⟨_, _, h₁⟩ := hc.exists_add_smul_mem hu
      obtain ⟨_, _, h₂⟩ := hc.exists_add_smul_mem (show star (-u) = -u by rw [star_neg, hu])
      rw [he0, smul_zero, add_zero] at h₁ h₂; exact hsep.2 u h₁ h₂
    rw [← realPart_add_I_smul_imaginaryPart x,
      hv0 _ (realPart_mem_hermitianSubspace x), hv0 _ (imaginaryPart_mem_hermitianSubspace x)]; simp
  · have hσ0 : ∀ σ ∈ coneStateSpace e c, σ x = 0 := fun σ hσ ↦
      norm_le_zero_iff.mp (h0 ▸ norm_apply_le_orderNorm hc hσ x)
    have hσs : ∀ σ ∈ coneStateSpace e c, σ (star x) = 0 := fun σ hσ ↦ by
      rw [coneStateSpace_map_star hc hσ x, hσ0 σ hσ, star_zero]
    have hh0 : ∀ u : V, star u = u → (∀ σ ∈ coneStateSpace e c, σ u = 0) → u = 0 := fun u hu hσu ↦
      hsep.2 u
        (harch ▸ (mem_coneAlgClosure_iff_states hc hneg hu).mpr fun σ hσ ↦ by rw [hσu σ hσ])
        (harch ▸ (mem_coneAlgClosure_iff_states hc hneg (by rw [star_neg, hu])).mpr fun σ hσ ↦ by
          rw [map_neg, hσu σ hσ, neg_zero])
    rw [← realPart_add_I_smul_imaginaryPart x,
      hh0 _ (realPart_mem_hermitianSubspace x) fun σ hσ ↦ by
        rw [realPart_apply, ← Complex.coe_smul, map_smul, map_add, hσ0 σ hσ, hσs σ hσ]; simp,
      hh0 _ (imaginaryPart_mem_hermitianSubspace x) fun σ hσ ↦ by
        rw [imaginaryPart_apply, ← Complex.coe_smul, map_smul, map_smul, map_sub,
          hσ0 σ hσ, hσs σ hσ]; simp]; simp

end StateSpaceTheory

/-! ### 6. Minimal and Maximal Quantizations `min c` and `max c` -/

section Quantizations

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
  [AddCommGroup W] [Module ℂ W]

/-- Minimal quantization `min c = S(c)^⊞` of a scalar cone `c` with respect to `(V, W)`. -/
def minQuantization (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) : QuantumSet V :=
  quantumPolar pair.flip (levelOneQuantumSet (pairedStateSpace pair e c))
/-- Maximal quantization `max c = c^{⊞⊞}` of a scalar cone `c` with respect to `(V, W)`. -/
def maxQuantization [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (c : Set V) : QuantumSet V :=
  quantumPolar pair.flip (quantumPolar pair (levelOneQuantumSet c))

theorem minQuantization_def (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) :
    minQuantization pair e c =
      quantumPolar pair.flip (levelOneQuantumSet (pairedStateSpace pair e c)) := rfl
theorem maxQuantization_def [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (c : Set V) :
    maxQuantization pair c =
      quantumPolar pair.flip (quantumPolar pair (levelOneQuantumSet c)) := rfl

private lemma posSemidef_of_const_fin1 {z : ℂ} (hz : 0 ≤ z) :
    (Matrix.of fun (_ _ : Fin 1) ↦ z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j
             simp [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im,
               (Complex.nonneg_iff.mp hz).2.symm], fun ξ ↦ ?_⟩
  have hval : star ξ ⬝ᵥ ((Matrix.of fun (_ _ : Fin 1) ↦ z) *ᵥ ξ) =
      ((Complex.normSq (ξ 0) : ℝ) : ℂ) * z := by
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, Matrix.of_apply, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]; ring
  exact hval ▸ mul_nonneg (Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩) hz

theorem mem_minQuantization_iff (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V) (c : Set V) {n : ℕ}
    (x : Matrix (Fin n) (Fin n) V) :
    x ∈ minQuantization pair e c n ↔
      xᴴ = x ∧ ∀ y ∈ pairedStateSpace pair e c,
        (Matrix.of fun i j : Fin n ↦ pair (x i j) y).PosSemidef := by
  change x ∈ quantumPolar pair.flip (levelOneQuantumSet (pairedStateSpace pair e c)) n ↔ _
  rw [mem_quantumPolar_iff, forall_mem_levelOneQuantumSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hre : (Matrix.of fun i j : Fin n ↦ pair (x i j) y) =
      (matrixPairingProd pair.flip (Matrix.of fun (_ _ : Fin 1) ↦ y) x).submatrix
        (finOneProdEquiv n) (finOneProdEquiv n) := by
    ext i j; simp [finOneProdEquiv, matrixPairingProd_apply, LinearMap.flip_apply]
  rw [hre, Matrix.posSemidef_submatrix_equiv]
theorem isQuantumCone_minQuantization [StarModule ℂ V] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V)
    (c : Set V) : IsQuantumCone (minQuantization pair e c) := isQuantumCone_quantumPolar pair.flip _
theorem isQuantumCone_maxQuantization [StarModule ℂ V] [StarAddMonoid W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (c : Set V) : IsQuantumCone (maxQuantization pair c) :=
  isQuantumCone_quantumPolar pair.flip _
private lemma isClosed_quantumPolar_flip [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hp : IsDualStarPair pair) (hsepL : pair.SeparatingLeft) (D : QuantumSet W) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (quantumPolar pair.flip D n) :=
  (show ∀ p : V →ₗ[ℂ] W →ₗ[ℂ] ℂ, p = pair →
      _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin p)) (quantumPolar pair.flip D n) →
      _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (quantumPolar pair.flip D n)
    by rintro _ rfl h; exact h) pair.flip.flip (LinearMap.flip_flip pair)
      (isClosed_quantumPolar pair.flip hp.flip hsepL D n)
theorem isClosed_minQuantization [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hp : IsDualStarPair pair) (hsepL : pair.SeparatingLeft) (e : V) (c : Set V) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (minQuantization pair e c n) :=
  isClosed_quantumPolar_flip pair hp hsepL _ n
theorem isClosed_maxQuantization [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hp : IsDualStarPair pair) (hsepL : pair.SeparatingLeft) (c : Set V) (n : ℕ) :
    _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (maxQuantization pair c n) :=
  isClosed_quantumPolar_flip pair hp hsepL _ n

/-- Taking the quantum polar of a Hermitian quantum set `U` agrees with taking the polar of its
generated quantum cone `U^c`. -/
theorem quantumPolar_quantumConeHull [StarModule ℂ V] [StarAddMonoid W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {U : QuantumSet V} (hU : U ⊆q QuantumSet.hermitian V) :
    quantumPolar pair (quantumConeHull U) = quantumPolar pair U := by
  refine QuantumSet.subset_antisymm (quantumPolar_antitone pair (subset_quantumConeHull U))
    fun n y hy ↦ ⟨hy.1, fun m z hz ↦ ?_⟩
  obtain ⟨k, ms, xs, as, hxs, rfl⟩ := (mem_quantumConeHull_iff hU).mp hz
  have hsum : matrixPairingProd pair
      (∑ i : Fin (k + 1), Matrix.opBimodule (as i)ᴴ (xs i) (as i)) y =
      ∑ i : Fin (k + 1), matrixPairingProd pair (Matrix.opBimodule (as i)ᴴ (xs i) (as i)) y := by
    ext ⟨p, s⟩ ⟨q, t⟩; simp [matrixPairingProd_apply, Matrix.sum_apply, map_sum]
  rw [hsum]; refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  rw [matrixPairingProd_opBimodule_left]
  let K := Matrix.kroneckerMap (· * ·) (as i) (1 : Matrix (Fin n) (Fin n) ℂ)
  have hK : Kᴴ = Matrix.kroneckerMap (· * ·) (as i)ᴴ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext ⟨p, s⟩ ⟨q, t⟩; by_cases hst : s = t <;> simp [K, hst, Ne.symm]
  exact hK ▸ (hy.2 (ms i) (xs i) (hxs i)).conjTranspose_mul_mul_same K

theorem isUnitalQuantumCone_maxQuantization [StarModule ℂ V] [StarAddMonoid W]
    (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {e : V} {c : Set V} (hc : IsUnitalCone e c) :
    IsUnitalQuantumCone e (maxQuantization pair c) := by
  have hU := levelOneQuantumSet_subset_hermitian_iff.mpr hc.1
  have hsub : quantumConeHull (levelOneQuantumSet c) ⊆q maxQuantization pair c := by
    rw [maxQuantization, ← quantumPolar_quantumConeHull pair hU]
    exact subset_quantumBipolar pair (isQuantumCone_quantumConeHull hU).1
  exact (lemPTT_coneHull hc).mono (isQuantumCone_maxQuantization pair c) hsub
theorem isUnitalQuantumCone_minQuantization [StarModule ℂ V] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {e : V} {c : Set V} (hc : IsUnitalCone e c) :
    IsUnitalQuantumCone e (minQuantization pair e c) := by
  have hsub : levelOneQuantumSet c ⊆q minQuantization pair e c := by
    rw [levelOneQuantumSet_subset_iff]; intro v hv
    rw [mem_levelOneSlice_iff, mem_minQuantization_iff]
    exact ⟨by ext i j; fin_cases i; fin_cases j; simpa using hc.star_eq hv,
      fun y hy ↦ by simpa only [Matrix.of_apply] using posSemidef_of_const_fin1 (hy.2 v hv)⟩
  exact (lemPTT_coneHull hc).mono (isQuantumCone_minQuantization pair e c)
    (quantumConeHull_min hsub (isQuantumCone_minQuantization pair e c))

/-- Every weakly closed quantum cone `C` containing `c` at level `1` contains `max c`. -/
theorem maxQuantization_subset_of_quantization [StarAddMonoid W] [StarModule ℂ W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) {c : Set V} (hc_ne : c.Nonempty)
    {C : QuantumSet V} (hC : IsQuantumCone C)
    (hclosed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (C n))
    (hsub : levelOneQuantumSet c ⊆q C) : maxQuantization pair c ⊆q C := by
  obtain ⟨v₀, hv₀⟩ := hc_ne
  have hb : maxQuantization pair c ⊆q quantumPolar pair.flip (quantumPolar pair C) :=
    quantumPolar_antitone pair.flip (quantumPolar_antitone pair hsub)
  rwa [t1_bipolar hp hC hclosed ⟨1, Matrix.of fun _ _ ↦ v₀, hsub 1 hv₀⟩] at hb
/-- Every quantum cone `C` whose level-`1` slice is contained in a unital cone `c` satisfies
`C ⊆q min c`. -/
theorem subset_minQuantization_of_quantization [StarModule ℂ V] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) (hsep : pair.SeparatingRight)
    {e : V} {c : Set V} (hc : IsUnitalCone e c) {C : QuantumSet V} (hC : IsQuantumCone C)
    (hslice : levelOneSlice C ⊆ c) : C ⊆q minQuantization pair e c := by
  have hstate_pol : levelOneQuantumSet (pairedStateSpace pair e c) ⊆q quantumPolar pair C := by
    rw [levelOneQuantumSet_subset_iff]; intro y hy
    have hy_h : (Matrix.of fun (_ _ : Fin 1) ↦ y)ᴴ = Matrix.of fun (_ _ : Fin 1) ↦ y := by
      ext i j; fin_cases i; fin_cases j
      simpa [Matrix.conjTranspose_apply] using pairedStateSpace_star_eq hp hsep hc hy
    rw [mem_levelOneSlice_iff, mem_quantumPolar_iff_scalarMatrixPairing hp hC hy_h]
    intro x hx
    have hx_s : x 0 0 ∈ levelOneSlice C := (mem_levelOneSlice_iff _ _).mpr
      ((show x = Matrix.of (fun _ _ : Fin 1 ↦ x 0 0) by
        ext i j; fin_cases i; fin_cases j; rfl) ▸ hx)
    simpa [scalarMatrixPairing_apply] using hy.2 (x 0 0) (hslice hx_s)
  exact QuantumSet.subset_trans (subset_quantumBipolar pair hC.1)
    (quantumPolar_antitone pair.flip hstate_pol)
theorem maxQuantization_subset_minQuantization [StarModule ℂ V] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) (hsep : pair.SeparatingRight)
    {e : V} {c : Set V} (hc : IsUnitalCone e c) :
    maxQuantization pair c ⊆q minQuantization pair e c := by
  refine quantumPolar_antitone pair.flip (levelOneQuantumSet_subset_iff.mpr fun y hy ↦ ?_)
  rw [mem_levelOneSlice_iff, mem_quantumPolar_iff, forall_mem_levelOneQuantumSet_iff]
  refine ⟨by ext i j; fin_cases i; fin_cases j
             simpa [Matrix.conjTranspose_apply] using pairedStateSpace_star_eq hp hsep hc hy,
    fun v hv ↦ ?_⟩
  have hre : matrixPairingProd pair (Matrix.of fun _ _ ↦ v) (Matrix.of fun _ _ ↦ y) =
      (Matrix.of fun (_ _ : Fin 1) ↦ pair v y).submatrix
        (finOneProdEquiv 1).symm (finOneProdEquiv 1).symm := by
    ext ⟨a, b⟩ ⟨d, f⟩; fin_cases a; fin_cases b; fin_cases d; fin_cases f; rfl
  rw [hre, Matrix.posSemidef_submatrix_equiv]; exact posSemidef_of_const_fin1 (hy.2 v hv)

/-- `max c` coincides with the `σ(V, W)`-closure of the generated quantum cone `c^c` for any
nonempty Hermitian subset `c ⊆ V_h` in a dual `*`-pair separating `V`. -/
theorem maxQuantization_eq_closure_coneHull [StarModule ℂ V] [StarAddMonoid W] [StarModule ℂ W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) (hsepL : pair.SeparatingLeft)
    {c : Set V} (hc_herm : c ⊆ {x : V | star x = x}) (hc_ne : c.Nonempty) :
    let _ : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
    maxQuantization pair c = (quantumConeHull (levelOneQuantumSet c)).closure := by
  let _ : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
  let U := levelOneQuantumSet c; let K := quantumConeHull U; let Kbar := K.closure
  have hU : U ⊆q QuantumSet.hermitian V := levelOneQuantumSet_subset_hermitian_iff.mpr hc_herm
  have hK : IsQuantumCone K := isQuantumCone_quantumConeHull hU
  have ht2 : T2Space (WeakBilin pair) := T2Space.of_injective_continuous
    (fun (v₁ v₂ : WeakBilin pair) h ↦ by
      let u₁ : V := v₁; let u₂ : V := v₂
      exact sub_eq_zero.mp (hsepL (u₁ - u₂) fun w ↦ by
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (congrFun h w)))
    (WeakBilin.coeFn_continuous pair)
  have hKbar_cone : IsQuantumCone Kbar := by
    refine ⟨fun n x hx ↦ ?_, fun {n} x y hx hy ↦ ?_, fun {m n} a x hx ↦ ?_⟩
    · let f : Matrix (Fin n) (Fin n) (WeakBilin pair) → Matrix (Fin n) (Fin n) (WeakBilin pair) :=
        fun u ↦ Matrix.conjTranspose (α := V) u
      have hch : _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) {u | f u = u} :=
        isClosed_eq (hp.continuous_conjTranspose_weakBilin n n) continuous_id
      exact closure_minimal (X := Matrix (Fin n) (Fin n) (WeakBilin pair)) (hK.1 n) hch hx
    · have hmem : ((x : Matrix (Fin n) (Fin n) (WeakBilin pair)),
          (y : Matrix (Fin n) (Fin n) (WeakBilin pair))) ∈
          _root_.closure ((K n : Set (Matrix (Fin n) (Fin n) (WeakBilin pair))) ×ˢ K n) := by
        rw [closure_prod_eq]; exact ⟨hx, hy⟩
      refine closure_mono (X := Matrix (Fin n) (Fin n) (WeakBilin pair))
        (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hK.add_mem hu hv)
        (image_closure_subset_closure_image (continuous_fst.add continuous_snd) ⟨_, hmem, rfl⟩)
    · have hcont : Continuous (fun u : Matrix (Fin m) (Fin m) (WeakBilin pair) ↦
          (Matrix.opBimodule aᴴ (u : Matrix (Fin m) (Fin m) V) a :
            Matrix (Fin n) (Fin n) (WeakBilin pair))) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          have heq : (fun u : Matrix (Fin m) (Fin m) (WeakBilin pair) ↦
              (Matrix.opBimodule aᴴ (u : Matrix (Fin m) (Fin m) V) a i j : WeakBilin pair)) =
              fun u ↦ ∑ k : Fin m, ∑ l : Fin m, (aᴴ i k * a l j) • u k l := by
            funext u; simp [Matrix.opBimodule_apply]
          rw [heq]; fun_prop
      exact closure_mono (X := Matrix (Fin n) (Fin n) (WeakBilin pair))
        (by rintro _ ⟨u, hu, rfl⟩; exact hK.opBimodule_mem a hu)
        (image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩)
  obtain ⟨v₀, hv₀⟩ := hc_ne
  have hpol_eq : quantumPolar pair U = quantumPolar pair Kbar :=
    (quantumPolar_quantumConeHull pair hU).symm.trans (quantumPolar_closure pair K).symm
  calc maxQuantization pair c
      = quantumPolar pair.flip (quantumPolar pair U) := rfl
    _ = quantumPolar pair.flip (quantumPolar pair Kbar) := by rw [hpol_eq]
    _ = Kbar := t1_bipolar hp hKbar_cone (fun _ ↦ isClosed_closure)
          ⟨1, Matrix.of fun _ _ ↦ v₀, subset_closure (subset_quantumConeHull U 1 hv₀)⟩

/-- If `W` realizes all states in `coneStateSpace e c` (for instance `W = (V, ‖·‖_e)*`), then
`min c ∩ V = c` for every Archimedean unital cone `c` with `-e ∉ c`. -/
theorem levelOneSlice_minQuantization_eq [StarModule ℂ V] {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    {e : V} {c : Set V} (hc : IsUnitalCone e c) (harch : IsArchimedeanCone e c) (hneg : -e ∉ c)
    (hstates : ∀ σ ∈ coneStateSpace e c, ∃ y : W, ∀ x : V, pair x y = σ x) :
    levelOneSlice (minQuantization pair e c) = c := by
  ext v; rw [mem_levelOneSlice_iff, mem_minQuantization_iff]
  refine ⟨fun ⟨hv_h, hpos⟩ ↦ ?_, fun hv ↦ ⟨?_, fun y hy ↦ by
      simpa only [Matrix.of_apply] using posSemidef_of_const_fin1 (hy.2 v hv)⟩⟩
  · have hv_star : star v = v := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) V ↦ M 0 0) hv_h
    rw [← harch, mem_coneAlgClosure_iff_states hc hneg hv_star]
    intro σ hσ; obtain ⟨y, hy⟩ := hstates σ hσ
    simpa [hy] using (hpos y ⟨by rw [hy, hσ.1], fun u hu ↦ by rw [hy]; exact hσ.2 u hu⟩).diag_nonneg
      (i := (0 : Fin 1))
  · ext i j; fin_cases i; fin_cases j; simpa using hc.star_eq hv
end Quantizations
end
end Papers.arxiv_1811_01170
