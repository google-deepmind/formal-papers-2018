module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_1812_07186.OperatorComposition
public import Papers.arxiv_1812_07186.Positivity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PDE-ODE Coupled System and Fundamental Representation Identities (Lemmas 6 & 7)

Formalizes the linear 1D PDE-ODE coupled system `\bar{\mathbf{A}}` on `ℝ^{n_o} × W^{2,2}[a, b]`
(Section 2.2, Eqs. (5)–(10)) and proves the exact partial integral representations of the
state `(x, z)` and spatial derivative `(x, z_s)` in terms of `(x, z_{ss})` (Lemma 6,
Eqs. (23)–(32)) as well as the fundamental representation of the coupled operator
`\bar{\mathbf{A}}` (Lemma 7, Eqs. (33)–(35) and Appendix A).

## Main declarations

- `PdeOdeSystem`: matrix-valued coefficients `(A, B, C, A₀, A₁, A₂, B₁, C₁, C_a, C_b, B_c, L₁..L₄)`
  of the coupled PDE-ODE system.
- `W22Function`: `W^{2,2}([a, b]; ℝ^{n_p})` state `(z, z_s, z_{ss})` with classical first derivative
  and absolutely continuous first derivative `z_s` having a.e. derivative `z_{ss} ∈ L₂^{n_p}[a, b]`.
- `fundamentalStatePIParams`, `fundamentalDerivPIParams`: kernels `{I, 0, 0, 0, G₁, G₂}` and
  `{I, 0, 0, 0, G₃, G₄}` of Lemma 6.
- `fundamental_identity_state_and_deriv`: Lemma 6 (Eqs. (23)–(32)).
- `PdeOdeSystem.coupledPIParams`, `PdeOdeSystem.literalCoupledPIParams`,
  `coupled_fundamental_representation`: repaired Lemma 7 (Eqs. (33)–(35)) and literal formula for
  formalization-note counterexamples.

## Source correspondence

- Section 2.2 (Eqs. (5)–(10)): coupled PDE-ODE operator `\bar{\mathbf{A}}`.
- Lemma 6 (Eqs. (23)–(32), `ifacconf.tex:512-559`): fundamental state and derivative identities.
- Lemma 7 (Eqs. (33)–(35), `ifacconf.tex:647-696`, and Appendix A):
  fundamental representation of `\bar{\mathbf{A}}` on `(x, z_{ss})`.

## Formalization notes

- Lemmas 6 and 7 state only that `B_c` has full row rank; well-posedness of `B_f(η)` requires
  invertibility `IsUnit (B_c * B_d)`.
- Lemma 7 (`ifacconf.tex:674-686` and Appendix A, Eq. (56), `ifacconf.tex:1269-1280`) places
  `B₁(s) L₄ C_a(s)`, `B₁(s) L₄ C_b(s)`, and `B₁(s) L₄ C₃(s)` into pointwise `S`/`Y` blocks instead
  of integral kernels `R₁(s, η) = R₂(s, η) = B₁(s) L₄ C_*(η)`; `coupledPIParams` incorporates the
  sharp repair while `literalCoupledPIParams` records the literal formula for counterexample
  verification in `ErrataCounterexamples.lean` (see `README.md` `## Formalization Notes` §§1–2).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

/-- Coefficients of a linear 1D PDE-ODE coupled system on `[a, b]` (Section 2.2,
Eqs. (5)–(9)). -/
structure PdeOdeSystem (a b : ℝ) (nₒ mₒ pₒ nₚ mₚ pₚ : ℕ) : Type where
  /-- ODE state matrix `A ∈ ℝ^{n_o × n_o}`. -/
  A : Matrix (Fin nₒ) (Fin nₒ) ℝ
  /-- ODE input matrix `B ∈ ℝ^{n_o × m_o}`. -/
  B : Matrix (Fin nₒ) (Fin mₒ) ℝ
  /-- ODE output matrix `C ∈ ℝ^{p_o × n_o}`. -/
  C : Matrix (Fin pₒ) (Fin nₒ) ℝ
  /-- Zero-order PDE reaction matrix `A₀(s) ∈ ℝ^{n_p × n_p}`. -/
  A0 : ℝ → Matrix (Fin nₚ) (Fin nₚ) ℝ
  /-- First-order PDE transport matrix `A₁(s) ∈ ℝ^{n_p × n_p}`. -/
  A1 : ℝ → Matrix (Fin nₚ) (Fin nₚ) ℝ
  /-- Second-order PDE diffusion matrix `A₂(s) ∈ ℝ^{n_p × n_p}`. -/
  A2 : ℝ → Matrix (Fin nₚ) (Fin nₚ) ℝ
  /-- PDE distributed input matrix `B₁(s) ∈ ℝ^{n_p × m_p}`. -/
  B1 : ℝ → Matrix (Fin nₚ) (Fin mₚ) ℝ
  /-- PDE boundary output matrix `C₁ ∈ ℝ^{p_p × 4 n_p}`. -/
  C1 : Matrix (Fin pₚ) (Fin (4 * nₚ)) ℝ
  /-- PDE state output weight `C_a(s) ∈ ℝ^{p_p × n_p}`. -/
  Ca : ℝ → Matrix (Fin pₚ) (Fin nₚ) ℝ
  /-- PDE derivative output weight `C_b(s) ∈ ℝ^{p_p × n_p}`. -/
  Cb : ℝ → Matrix (Fin pₚ) (Fin nₚ) ℝ
  /-- Boundary condition matrix `B_c ∈ ℝ^{2 n_p × 4 n_p}`. -/
  Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ
  /-- Interconnection block `L₁ ∈ ℝ^{m_o × p_o}`. -/
  L1 : Matrix (Fin mₒ) (Fin pₒ) ℝ
  /-- Interconnection block `L₂ ∈ ℝ^{m_o × p_p}`. -/
  L2 : Matrix (Fin mₒ) (Fin pₚ) ℝ
  /-- Interconnection block `L₃ ∈ ℝ^{m_p × p_o}`. -/
  L3 : Matrix (Fin mₚ) (Fin pₒ) ℝ
  /-- Interconnection block `L₄ ∈ ℝ^{m_p × p_p}`. -/
  L4 : Matrix (Fin mₚ) (Fin pₚ) ℝ
  /-- Continuity of `A₀` on `[a, b]`. -/
  continuousOn_A0 : ContinuousOn A0 (Icc a b)
  /-- Continuity of `A₁` on `[a, b]`. -/
  continuousOn_A1 : ContinuousOn A1 (Icc a b)
  /-- Continuity of `A₂` on `[a, b]`. -/
  continuousOn_A2 : ContinuousOn A2 (Icc a b)
  /-- Continuity of `B₁` on `[a, b]`. -/
  continuousOn_B1 : ContinuousOn B1 (Icc a b)
  /-- Continuity of `C_a` on `[a, b]`. -/
  continuousOn_Ca : ContinuousOn Ca (Icc a b)
  /-- Continuity of `C_b` on `[a, b]`. -/
  continuousOn_Cb : ContinuousOn Cb (Icc a b)

/-- A function `z ∈ W^{2,2}([a, b]; ℝ^{n_p})` represented by its pointwise value `z`, continuous
first spatial derivative `z_s`, and square-integrable second spatial derivative `z_{ss}`
(Section 2.1 and Eq. (8)). -/
structure W22Function (a b : ℝ) (nₚ : ℕ) : Type where
  /-- Spatial profile `z(s) ∈ ℝ^{n_p}`. -/
  z : ℝ → StateVec nₚ
  /-- First spatial derivative `z_s(s) ∈ ℝ^{n_p}`. -/
  zs : ℝ → StateVec nₚ
  /-- Second spatial derivative `z_{ss} ∈ L₂^{n_p}[a, b]`. -/
  zss : L2State a b nₚ
  /-- Continuity of `z` on `[a, b]`. -/
  continuousOn_z : ContinuousOn z (Icc a b)
  /-- Continuity of `z_s` on `[a, b]`. -/
  continuousOn_zs : ContinuousOn zs (Icc a b)
  /-- Classical differentiability `z'(s) = z_s(s)` on `(a, b)`. -/
  hasDerivAt_z : ∀ s ∈ Ioo a b, HasDerivAt z (zs s) s
  /-- Absolute continuity of `z_s` on `[a, b]`. -/
  ac_zs : AbsolutelyContinuousOnInterval zs a b
  /-- Almost-everywhere differentiability `z_s'(s) = z_{ss}(s)` on `(a, b)`. -/
  ae_hasDerivAt_zs : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioo a b)), HasDerivAt zs (zss s) s

private lemma memLp_continuousOn_Icc {a b : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (hC s hs).trans (le_max_left C 0)

/-- Embed the continuous profile `w.z` into `L₂^{n_p}[a, b]`. -/
noncomputable def W22Function.toL2 {a b : ℝ} {nₚ : ℕ}
    (w : W22Function a b nₚ) : L2State a b nₚ :=
  (memLp_continuousOn_Icc w.continuousOn_z).toLp w.z

/-- Embed the continuous derivative `w.zs` into `L₂^{n_p}[a, b]`. -/
noncomputable def W22Function.zsToL2 {a b : ℝ} {nₚ : ℕ}
    (w : W22Function a b nₚ) : L2State a b nₚ :=
  (memLp_continuousOn_Icc w.continuousOn_zs).toLp w.zs

lemma W22Function.toL2_ae_eq {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) :
    (w.toL2 : ℝ → StateVec nₚ) =ᵐ[MeasureTheory.volume.restrict (Icc a b)] w.z :=
  (memLp_continuousOn_Icc w.continuousOn_z).coeFn_toLp

lemma W22Function.zsToL2_ae_eq {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) :
    (w.zsToL2 : ℝ → StateVec nₚ) =ᵐ[MeasureTheory.volume.restrict (Icc a b)] w.zs :=
  (memLp_continuousOn_Icc w.continuousOn_zs).coeFn_toLp

/-- Boundary trace vector `z_b = col(z(a), z(b), z_s(a), z_s(b)) ∈ ℝ^{4 n_p}` (Eq. (8)). -/
def W22Function.boundaryTrace {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) :
    StateVec (4 * nₚ) :=
  WithLp.toLp 2 fun i ↦
    let blk := i.val / nₚ
    let idx : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ (by
      have : nₚ ≠ 0 := by rintro rfl; exact Fin.elim0 (i.cast (by omega))
      omega)⟩
    if blk = 0 then (w.z a).ofLp idx
    else if blk = 1 then (w.z b).ofLp idx
    else if blk = 2 then (w.zs a).ofLp idx
    else (w.zs b).ofLp idx

theorem W22Function.boundaryTrace_apply {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ)
    (i : Fin (4 * nₚ)) :
    (w.boundaryTrace).ofLp i =
      let blk := i.val / nₚ
      let idx : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ (by
        have : nₚ ≠ 0 := by rintro rfl; exact Fin.elim0 (i.cast (by omega))
        omega)⟩
      if blk = 0 then (w.z a).ofLp idx
      else if blk = 1 then (w.z b).ofLp idx
      else if blk = 2 then (w.zs a).ofLp idx
      else (w.zs b).ofLp idx := by
  rfl

/-- Initial boundary vector `col(z(a), z_s(a)) ∈ ℝ^{2 n_p}`. -/
def W22Function.initialTrace {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) :
    StateVec (2 * nₚ) :=
  WithLp.toLp 2 fun i ↦
    let blk := i.val / nₚ
    let idx : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ (by
      have : nₚ ≠ 0 := by rintro rfl; exact Fin.elim0 (i.cast (by omega))
      omega)⟩
    if blk = 0 then (w.z a).ofLp idx else (w.zs a).ofLp idx

/-- Matrix `B_d ∈ ℝ^{4 n_p × 2 n_p}` relating `z_b` to `col(z(a), z_s(a))` (Lemma 6,
Eq. (32)). -/
def boundaryBd (a b : ℝ) (nₚ : ℕ) : Matrix (Fin (4 * nₚ)) (Fin (2 * nₚ)) ℝ :=
  Matrix.of fun i j ↦
    if i.val % nₚ = j.val % nₚ then
      let rb := i.val / nₚ
      let cb := j.val / nₚ
      if rb = 0 ∧ cb = 0 then 1
      else if rb = 1 ∧ cb = 0 then 1
      else if rb = 1 ∧ cb = 1 then b - a
      else if rb = 2 ∧ cb = 1 then 1
      else if rb = 3 ∧ cb = 1 then 1
      else 0
    else 0

@[simp]
theorem boundaryBd_apply (a b : ℝ) (nₚ : ℕ) (i : Fin (4 * nₚ)) (j : Fin (2 * nₚ)) :
    boundaryBd a b nₚ i j =
      if i.val % nₚ = j.val % nₚ then
        let rb := i.val / nₚ
        let cb := j.val / nₚ
        if rb = 0 ∧ cb = 0 then 1
        else if rb = 1 ∧ cb = 0 then 1
        else if rb = 1 ∧ cb = 1 then b - a
        else if rb = 2 ∧ cb = 1 then 1
        else if rb = 3 ∧ cb = 1 then 1
        else 0
      else 0 := by rfl

/-- Column matrix `E(η) = col(0, (b - η) I, 0, I) ∈ ℝ^{4 n_p × n_p}` (Eq. (31)). -/
def boundaryKernelCol (b : ℝ) (nₚ : ℕ) (η : ℝ) : Matrix (Fin (4 * nₚ)) (Fin nₚ) ℝ :=
  Matrix.of fun i k ↦
    if i.val % nₚ = k.val then
      let rb := i.val / nₚ
      if rb = 1 then b - η
      else if rb = 3 then 1
      else 0
    else 0

@[simp]
theorem boundaryKernelCol_apply (b : ℝ) (nₚ : ℕ) (η : ℝ) (i : Fin (4 * nₚ)) (k : Fin nₚ) :
    boundaryKernelCol b nₚ η i k =
      if i.val % nₚ = k.val then
        let rb := i.val / nₚ
        if rb = 1 then b - η
        else if rb = 3 then 1
        else 0
      else 0 := by rfl

/-- Row selector `[I, (s - a) I] ∈ ℝ^{n_p × 2 n_p}` (Eq. (29)). -/
def boundaryRowSelA (a : ℝ) (nₚ : ℕ) (s : ℝ) : Matrix (Fin nₚ) (Fin (2 * nₚ)) ℝ :=
  Matrix.of fun k j ↦
    if k.val = j.val % nₚ then
      if j.val / nₚ = 0 then 1 else s - a
    else 0

@[simp]
theorem boundaryRowSelA_apply (a : ℝ) (nₚ : ℕ) (s : ℝ) (k : Fin nₚ) (j : Fin (2 * nₚ)) :
    boundaryRowSelA a nₚ s k j =
      if k.val = j.val % nₚ then
        if j.val / nₚ = 0 then 1 else s - a
      else 0 := by rfl

/-- Row selector `[0, I] ∈ ℝ^{n_p × 2 n_p}` (Eq. (30)). -/
def boundaryRowSelB (nₚ : ℕ) : Matrix (Fin nₚ) (Fin (2 * nₚ)) ℝ :=
  Matrix.of fun k j ↦
    if k.val = j.val % nₚ ∧ j.val / nₚ = 1 then 1 else 0

@[simp]
theorem boundaryRowSelB_apply (nₚ : ℕ) (k : Fin nₚ) (j : Fin (2 * nₚ)) :
    boundaryRowSelB nₚ k j =
      if k.val = j.val % nₚ ∧ j.val / nₚ = 1 then 1 else 0 := by rfl

/-- Kernel `B_f(η) = (B_c B_d)⁻¹ B_c E(η) ∈ ℝ^{2 n_p × n_p}` (Eq. (31)). -/
noncomputable def fundamentalBf {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (η : ℝ) :
    Matrix (Fin (2 * nₚ)) (Fin nₚ) ℝ :=
  Ring.inverse (Bc * boundaryBd a b nₚ) * Bc * boundaryKernelCol b nₚ η

theorem fundamentalBf_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (η : ℝ) :
    fundamentalBf (a := a) (b := b) Bc η =
      Ring.inverse (Bc * boundaryBd a b nₚ) * Bc * boundaryKernelCol b nₚ η := by rfl

/-- Kernel `B_a(s, η) = -[I, (s - a) I] B_f(η) ∈ ℝ^{n_p × n_p}` (Eq. (29)). -/
noncomputable def fundamentalBa {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  -(boundaryRowSelA a nₚ s * fundamentalBf (a := a) (b := b) Bc η)

theorem fundamentalBa_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    fundamentalBa (a := a) (b := b) Bc s η =
      -(boundaryRowSelA a nₚ s * fundamentalBf (a := a) (b := b) Bc η) := by rfl

/-- Kernel `B_b(η) = -[0, I] B_f(η) ∈ ℝ^{n_p × n_p}` (Eq. (30)). -/
noncomputable def fundamentalBb {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  -(boundaryRowSelB nₚ * fundamentalBf (a := a) (b := b) Bc η)

theorem fundamentalBb_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (η : ℝ) :
    fundamentalBb (a := a) (b := b) Bc η =
      -(boundaryRowSelB nₚ * fundamentalBf (a := a) (b := b) Bc η) := by rfl

/-- Green-function kernel `G₁(s, η) = B_a(s, η) + (s - η) I` (Lemma 6, Eq. (25)). -/
noncomputable def fundamentalG1 {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  fundamentalBa (a := a) (b := b) Bc s η + (s - η) • (1 : Matrix (Fin nₚ) (Fin nₚ) ℝ)

theorem fundamentalG1_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    fundamentalG1 (a := a) (b := b) Bc s η =
      fundamentalBa (a := a) (b := b) Bc s η +
        (s - η) • (1 : Matrix (Fin nₚ) (Fin nₚ) ℝ) := by rfl

/-- Green-function kernel `G₂(s, η) = B_a(s, η)` (Lemma 6, Eq. (26)). -/
noncomputable def fundamentalG2 {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  fundamentalBa (a := a) (b := b) Bc s η

theorem fundamentalG2_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    fundamentalG2 (a := a) (b := b) Bc s η =
      fundamentalBa (a := a) (b := b) Bc s η := by rfl

/-- Green-function kernel `G₃(s, η) = B_b(η) + I` (Lemma 6, Eq. (27)). -/
noncomputable def fundamentalG3 {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (_s η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  fundamentalBb (a := a) (b := b) Bc η + 1

theorem fundamentalG3_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    fundamentalG3 (a := a) (b := b) Bc s η =
      fundamentalBb (a := a) (b := b) Bc η + 1 := by rfl

/-- Green-function kernel `G₄(s, η) = B_b(η)` (Lemma 6, Eq. (28)). -/
noncomputable def fundamentalG4 {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (_s η : ℝ) :
    Matrix (Fin nₚ) (Fin nₚ) ℝ :=
  fundamentalBb (a := a) (b := b) Bc η

theorem fundamentalG4_def {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    fundamentalG4 (a := a) (b := b) Bc s η =
      fundamentalBb (a := a) (b := b) Bc η := by rfl

private lemma continuousOn_boundaryKernelCol (b : ℝ) (nₚ : ℕ) (S : Set ℝ) :
    ContinuousOn (boundaryKernelCol b nₚ) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ ?_
  simp only [boundaryKernelCol, Matrix.of_apply]
  split_ifs <;> fun_prop

private lemma continuousOn_boundaryRowSelA (a : ℝ) (nₚ : ℕ) (S : Set ℝ) :
    ContinuousOn (boundaryRowSelA a nₚ) S := by
  refine continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [boundaryRowSelA, Matrix.of_apply]
  split_ifs <;> fun_prop

private lemma continuousOn_fundamentalBf {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (S : Set ℝ) :
    ContinuousOn (fundamentalBf (a := a) (b := b) Bc) S :=
  continuousOn_matrix_mul continuousOn_const (continuousOn_boundaryKernelCol b nₚ S)

private lemma continuousOn_fundamentalBa {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (S : Set (ℝ × ℝ)) :
    ContinuousOn (Function.uncurry (fundamentalBa (a := a) (b := b) Bc)) S :=
  (continuousOn_matrix_mul
    ((continuousOn_boundaryRowSelA a nₚ univ).comp continuousOn_fst (fun _ _ ↦ mem_univ _))
    ((continuousOn_fundamentalBf (a := a) (b := b) Bc univ).comp continuousOn_snd
      (fun _ _ ↦ mem_univ _))).neg

private lemma continuousOn_fundamentalBb {a b : ℝ} {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (S : Set (ℝ × ℝ)) :
    ContinuousOn (Function.uncurry fun _ η ↦ fundamentalBb (a := a) (b := b) Bc η) S :=
  (continuousOn_matrix_mul continuousOn_const
    ((continuousOn_fundamentalBf (a := a) (b := b) Bc univ).comp continuousOn_snd
      (fun _ _ ↦ mem_univ _))).neg

/-- Partial integral operator parameters `{I, 0, 0, 0, G₁, G₂}` mapping `(x, z_{ss})` to
`(x, z)` in Lemma 6 (Eq. (23)). -/
noncomputable def fundamentalStatePIParams (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) : PIParams a b nₒ nₚ where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 0
  R1 := fundamentalG1 (a := a) (b := b) Bc
  R2 := fundamentalG2 (a := a) (b := b) Bc
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 :=
    (continuousOn_fundamentalBa (a := a) (b := b) Bc _).add
      ((continuous_fst.sub continuous_snd).continuousOn.smul continuousOn_const)
  continuousOn_R2 := continuousOn_fundamentalBa (a := a) (b := b) Bc _

@[simp]
theorem fundamentalStatePIParams_P (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).P = 1 := by rfl

@[simp]
theorem fundamentalStatePIParams_Q1 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).Q1 s = 0 := by rfl

@[simp]
theorem fundamentalStatePIParams_Q2 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).Q2 s = 0 := by rfl

@[simp]
theorem fundamentalStatePIParams_S (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).S s = 0 := by rfl

@[simp]
theorem fundamentalStatePIParams_R1 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).R1 s η =
      fundamentalG1 (a := a) (b := b) Bc s η := by rfl

@[simp]
theorem fundamentalStatePIParams_R2 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    (fundamentalStatePIParams a b nₒ nₚ Bc).R2 s η =
      fundamentalG2 (a := a) (b := b) Bc s η := by rfl

/-- Partial integral operator parameters `{I, 0, 0, 0, G₃, G₄}` mapping `(x, z_{ss})` to
`(x, z_s)` in Lemma 6 (Eq. (24)). -/
noncomputable def fundamentalDerivPIParams (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) : PIParams a b nₒ nₚ where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 0
  R1 := fundamentalG3 (a := a) (b := b) Bc
  R2 := fundamentalG4 (a := a) (b := b) Bc
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := (continuousOn_fundamentalBb (a := a) (b := b) Bc _).add continuousOn_const
  continuousOn_R2 := continuousOn_fundamentalBb (a := a) (b := b) Bc _

@[simp]
theorem fundamentalDerivPIParams_P (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).P = 1 := by rfl

@[simp]
theorem fundamentalDerivPIParams_Q1 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).Q1 s = 0 := by rfl

@[simp]
theorem fundamentalDerivPIParams_Q2 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).Q2 s = 0 := by rfl

@[simp]
theorem fundamentalDerivPIParams_S (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s : ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).S s = 0 := by rfl

@[simp]
theorem fundamentalDerivPIParams_R1 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).R1 s η =
      fundamentalG3 (a := a) (b := b) Bc s η := by rfl

@[simp]
theorem fundamentalDerivPIParams_R2 (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (s η : ℝ) :
    (fundamentalDerivPIParams a b nₒ nₚ Bc).R2 s η =
      fundamentalG4 (a := a) (b := b) Bc s η := by rfl

private lemma toEuclideanLin_one_apply {p : ℕ} (v : StateVec p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_zero_apply {p q : ℕ} (v : StateVec q) :
    (0 : Matrix (Fin p) (Fin q) ℝ).toEuclideanLin v = 0 := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_neg_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (v : StateVec q) :
    (-A).toEuclideanLin v = -(A.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.neg_mulVec (WithLp.ofLp v) A)

private lemma clm_apply_intervalIntegral {u v : ℝ} {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) {f : ℝ → StateVec q}
    (hf : IntervalIntegrable f volume u v) :
    M.toEuclideanLin (∫ η in u..v, f η) = ∫ η in u..v, M.toEuclideanLin (f η) :=
  (M.toEuclideanLin.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

private lemma w22_zs_sub_eq {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {nₚ : ℕ} (w : W22Function a b nₚ) :
    ∫ η in u..v, w.zss η = w.zs v - w.zs u := by
  have hac : AbsolutelyContinuousOnInterval w.zs u v :=
    w.ac_zs.mono (uIcc_subset_uIcc
      (by rw [uIcc_of_le (hau.trans (huv.trans hvb))]; exact ⟨hau, huv.trans hvb⟩)
      (by rw [uIcc_of_le (hau.trans (huv.trans hvb))]; exact ⟨hau.trans huv, hvb⟩))
  have hae : ∀ᵐ t, t ∈ uIoc u v → HasDerivAt w.zs (w.zss t) t := by
    rw [uIoc_of_le huv]
    have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hau hvb
    have hae' := w.ae_hasDerivAt_zs
    rw [ae_restrict_iff' measurableSet_Ioo] at hae'
    filter_upwards [hae', compl_mem_ae_iff.mpr (measure_singleton v)] with t ht hne ht_ioc
    exact ht (hsub ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne⟩)
  exact hac.integral_eq_sub_of_ae_hasDerivAt hae

private lemma w22_z_sub_eq {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {nₚ : ℕ} (w : W22Function a b nₚ) :
    ∫ θ in u..v, w.zs θ = w.z v - w.z u := by
  have hcont : ContinuousOn w.z (Icc u v) :=
    w.continuousOn_z.mono (Icc_subset_Icc hau hvb)
  have hint : IntervalIntegrable w.zs volume u v :=
    (w.continuousOn_zs.mono (Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont
    (fun θ hθ ↦ w.hasDerivAt_z θ (Ioo_subset_Ioo hau hvb hθ)) hint

private lemma w22_taylor_eq {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    {nₚ : ℕ} (w : W22Function a b nₚ) :
    w.z s = w.z a + (s - a) • w.zs a + ∫ η in a..s, (s - η) • w.zss η := by
  have h1 := w22_z_sub_eq le_rfl has hsb w
  have hz_int : IntegrableOn (⇑w.zss) (Icc a s) :=
    ((Lp.memLp w.zss).integrable one_le_two).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_right hsb) le_rfl)
  have hi_const : IntervalIntegrable (fun _ : ℝ ↦ w.zs a) volume a s :=
    intervalIntegrable_const
  have hi_int : IntervalIntegrable (fun θ ↦ ∫ η in a..θ, w.zss η) volume a s := by
    have hcont : ContinuousOn (fun θ ↦ ∫ η in a..θ, w.zss η) (Icc a s) := by
      refine ((w.continuousOn_zs.mono (Icc_subset_Icc_right hsb)).sub
        (continuousOn_const (c := w.zs a))).congr ?_
      intro θ hθ
      dsimp only
      exact w22_zs_sub_eq le_rfl hθ.1 (hθ.2.trans hsb) w
    exact hcont.intervalIntegrable_of_Icc has
  have h2 : ∫ θ in a..s, w.zs θ = (s - a) • w.zs a + ∫ θ in a..s, ∫ η in a..θ, w.zss η := by
    have hcongr : ∫ θ in a..s, w.zs θ = ∫ θ in a..s, (w.zs a + ∫ η in a..θ, w.zss η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le has] at hθ
      rw [w22_zs_sub_eq le_rfl hθ.1 (hθ.2.trans hsb) w]
      abel
    rw [hcongr, intervalIntegral.integral_add hi_const hi_int,
      intervalIntegral.integral_const]
  have hswap : (∫ θ in a..s, ∫ η in a..θ, w.zss η) = ∫ η in a..s, (s - η) • w.zss η := by
    have : IsFiniteMeasure (volume.restrict (Icc a s)) := ⟨by simp⟩
    have hΦ : IntegrableOn (Function.uncurry fun (_ : ℝ) η ↦ w.zss η) (Icc a s ×ˢ Icc a s) := by
      rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact (hz_int : Integrable (⇑w.zss) (volume.restrict (Icc a s))).comp_snd
        (volume.restrict (Icc a s))
    rw [intervalIntegral_swap_le has hΦ]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [intervalIntegral.integral_const]
  rw [h1] at h2
  have hza : w.z s = w.z a + (w.z s - w.z a) := by abel
  rw [hza, h2, hswap, add_assoc]

private lemma add_fin_div_n {nₚ : ℕ} (j : Fin nₚ) : (nₚ + j.val) / nₚ = 1 := by
  have hn_pos : 0 < nₚ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  rw [Nat.add_div_left _ hn_pos, Nat.div_eq_of_lt j.isLt, zero_add]

private lemma add_fin_mod_n {nₚ : ℕ} (j : Fin nₚ) : (nₚ + j.val) % nₚ = j.val := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private lemma sum_fin2n_initialTrace {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ)
    (f : Fin (2 * nₚ) → ℝ) :
    (∑ j : Fin (2 * nₚ), f j * (w.initialTrace).ofLp j) =
      (∑ j₀ : Fin nₚ, f ⟨j₀.val, by omega⟩ * (w.z a).ofLp j₀) +
        ∑ j₁ : Fin nₚ, f ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁ := by
  have h2n : 2 * nₚ = nₚ + nₚ := by omega
  let e : Fin nₚ ⊕ Fin nₚ ≃ Fin (2 * nₚ) := finSumFinEquiv.trans (finCongr h2n.symm)
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    have he0 : e (Sum.inl j₀) = ⟨j₀.val, by omega⟩ := by ext; simp [e]
    rw [he0]
    simp only [W22Function.initialTrace, WithLp.ofLp_toLp, Nat.div_eq_of_lt j₀.isLt,
      Nat.mod_eq_of_lt j₀.isLt, ↓reduceIte, Fin.eta]
  · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have he1 : e (Sum.inr j₁) = ⟨nₚ + j₁.val, by omega⟩ := by ext; simp [e, add_comm]
    rw [he1]
    simp only [W22Function.initialTrace, WithLp.ofLp_toLp, add_fin_div_n j₁,
      add_fin_mod_n j₁, one_ne_zero, ↓reduceIte, Fin.eta]

private lemma rowSelA_initialTrace {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) (s : ℝ) :
    (boundaryRowSelA a nₚ s).toEuclideanLin w.initialTrace = w.z a + (s - a) • w.zs a := by
  ext k
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [sum_fin2n_initialTrace]
  have h1 : (∑ j₀ : Fin nₚ, boundaryRowSelA a nₚ s k ⟨j₀.val, by omega⟩ * (w.z a).ofLp j₀) =
      (w.z a).ofLp k := by
    have hcongr : (∑ j₀ : Fin nₚ, boundaryRowSelA a nₚ s k ⟨j₀.val, by omega⟩ * (w.z a).ofLp j₀) =
        ∑ j₀ : Fin nₚ, if k = j₀ then (w.z a).ofLp j₀ else 0 := by
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      have hdiv : j₀.val / nₚ = 0 := Nat.div_eq_of_lt j₀.isLt
      have hmod : j₀.val % nₚ = j₀.val := Nat.mod_eq_of_lt j₀.isLt
      simp only [boundaryRowSelA, Matrix.of_apply, hdiv, hmod, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq Finset.univ k]
    simp
  have h2 : (∑ j₁ : Fin nₚ,
      boundaryRowSelA a nₚ s k ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁) =
      (s - a) * (w.zs a).ofLp k := by
    have hcongr : (∑ j₁ : Fin nₚ,
        boundaryRowSelA a nₚ s k ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁) =
        ∑ j₁ : Fin nₚ, if k = j₁ then (s - a) * (w.zs a).ofLp j₁ else 0 := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [boundaryRowSelA, Matrix.of_apply, add_fin_div_n j₁, add_fin_mod_n j₁,
        one_ne_zero, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq Finset.univ k]
    simp
  rw [h1, h2]

private lemma rowSelB_initialTrace {a b : ℝ} {nₚ : ℕ} (w : W22Function a b nₚ) :
    (boundaryRowSelB nₚ).toEuclideanLin w.initialTrace = w.zs a := by
  ext k
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [sum_fin2n_initialTrace]
  have h1 : (∑ j₀ : Fin nₚ, boundaryRowSelB nₚ k ⟨j₀.val, by omega⟩ * (w.z a).ofLp j₀) = 0 := by
    refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
    have hdiv : j₀.val / nₚ = 0 := Nat.div_eq_of_lt j₀.isLt
    simp [boundaryRowSelB, hdiv]
  have h2 : (∑ j₁ : Fin nₚ, boundaryRowSelB nₚ k ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁) =
      (w.zs a).ofLp k := by
    have hcongr : (∑ j₁ : Fin nₚ,
        boundaryRowSelB nₚ k ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁) =
        ∑ j₁ : Fin nₚ, if k = j₁ then (w.zs a).ofLp j₁ else 0 := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [boundaryRowSelB, Matrix.of_apply, add_fin_div_n j₁, add_fin_mod_n j₁,
        and_true, Fin.ext_iff]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq Finset.univ k]
    simp
  rw [h1, h2, zero_add]

private lemma w22_boundaryTrace_eq {a b : ℝ} (hab : a ≤ b) {nₚ : ℕ} (w : W22Function a b nₚ) :
    w.boundaryTrace =
      (boundaryBd a b nₚ).toEuclideanLin w.initialTrace +
        ∫ η in a..b, (boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η) := by
  have hcol_int : IntervalIntegrable
      (fun η ↦ (boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_boundaryKernelCol b nₚ (Icc a b)) w.zss
  have hzb := w22_taylor_eq hab le_rfl w
  have hzsb := w22_zs_sub_eq le_rfl hab le_rfl w
  ext i
  have hn_pos : 0 < nₚ :=
    Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 (i.cast (by omega)))
  let k : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ hn_pos⟩
  have hrb : i.val / nₚ < 4 := Nat.div_lt_of_lt_mul (by omega)
  rw [WithLp.ofLp_add, Pi.add_apply]
  have heval := ContinuousLinearMap.intervalIntegral_comp_comm
    (PiLp.proj 2 (fun _ : Fin (4 * nₚ) ↦ ℝ) i : StateVec (4 * nₚ) →L[ℝ] ℝ) hcol_int
  simp only [PiLp.proj_apply] at heval
  rw [← heval]
  have hbd_sum : ((boundaryBd a b nₚ).toEuclideanLin w.initialTrace).ofLp i =
      (if i.val / nₚ = 0 then (w.z a).ofLp k
       else if i.val / nₚ = 1 then (w.z a).ofLp k + (b - a) * (w.zs a).ofLp k
       else if i.val / nₚ = 2 then (w.zs a).ofLp k
       else (w.zs a).ofLp k) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [sum_fin2n_initialTrace]
    have hs1 : (∑ j₀ : Fin nₚ, boundaryBd a b nₚ i ⟨j₀.val, by omega⟩ * (w.z a).ofLp j₀) =
        ∑ j₀ : Fin nₚ, if k = j₀ then
          (if i.val / nₚ = 0 ∨ i.val / nₚ = 1 then (w.z a).ofLp j₀ else 0) else 0 := by
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      have hdiv : j₀.val / nₚ = 0 := Nat.div_eq_of_lt j₀.isLt
      have hmod : j₀.val % nₚ = j₀.val := Nat.mod_eq_of_lt j₀.isLt
      simp only [boundaryBd, Matrix.of_apply, hdiv, hmod, Fin.ext_iff, k]
      by_cases hk : i.val % nₚ = j₀.val
      · simp only [hk, ↓reduceIte]
        interval_cases (i.val / nₚ) <;> simp
      · simp [hk]
    have hs2 : (∑ j₁ : Fin nₚ,
        boundaryBd a b nₚ i ⟨nₚ + j₁.val, by omega⟩ * (w.zs a).ofLp j₁) =
        ∑ j₁ : Fin nₚ, if k = j₁ then
          (if i.val / nₚ = 1 then (b - a) * (w.zs a).ofLp j₁
           else if i.val / nₚ = 2 ∨ i.val / nₚ = 3 then (w.zs a).ofLp j₁ else 0) else 0 := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [boundaryBd, Matrix.of_apply, add_fin_div_n j₁, add_fin_mod_n j₁, Fin.ext_iff, k]
      by_cases hk : i.val % nₚ = j₁.val
      · simp only [hk, ↓reduceIte]
        interval_cases (i.val / nₚ) <;> simp
      · simp [hk]
    rw [hs1, hs2, Finset.sum_ite_eq Finset.univ k, Finset.sum_ite_eq Finset.univ k]
    simp only [Finset.mem_univ, ↓reduceIte]
    interval_cases (i.val / nₚ) <;> simp
  have hcol_sum : (∫ η in a..b, ((boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)).ofLp i) =
      if i.val / nₚ = 1 then (∫ η in a..b, (b - η) • w.zss η).ofLp k
      else if i.val / nₚ = 3 then (∫ η in a..b, w.zss η).ofLp k
      else 0 := by
    have hpt : ∀ η, ((boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)).ofLp i =
        if i.val / nₚ = 1 then ((b - η) • w.zss η).ofLp k
        else if i.val / nₚ = 3 then (w.zss η).ofLp k
        else 0 := by
      intro η
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        boundaryKernelCol, Matrix.of_apply]
      have hcongr : (∑ j : Fin nₚ,
          (if i.val % nₚ = j.val then
            if i.val / nₚ = 1 then b - η else if i.val / nₚ = 3 then 1 else 0
          else 0) * (w.zss η).ofLp j) =
          ∑ j : Fin nₚ, if k = j then
            (if i.val / nₚ = 1 then (b - η) * (w.zss η).ofLp j
             else if i.val / nₚ = 3 then (w.zss η).ofLp j else 0) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.ext_iff, k]
        split_ifs <;> ring
      rw [hcongr, Finset.sum_ite_eq Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    have hz_int : IntervalIntegrable (⇑w.zss) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (IntegrableOn.mono_set ((Lp.memLp w.zss).integrable one_le_two) Ioc_subset_Icc_self)
    have hsmul_int : IntervalIntegrable (fun η ↦ (b - η) • w.zss η) volume a b := by
      have hfn : (fun η ↦ (b - η) • w.zss η) =
          fun η ↦ ((b - η) • (1 : Matrix (Fin nₚ) (Fin nₚ) ℝ)).toEuclideanLin (w.zss η) := by
        ext η j; simp [Matrix.toEuclideanLin]
      rw [hfn]
      exact intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        ((continuous_const.sub continuous_id).continuousOn.smul continuousOn_const) w.zss
    interval_cases (i.val / nₚ)
    · simp
    · simp only [↓reduceIte]
      exact ContinuousLinearMap.intervalIntegral_comp_comm
        (PiLp.proj 2 (fun _ : Fin nₚ ↦ ℝ) k : StateVec nₚ →L[ℝ] ℝ) hsmul_int
    · simp
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact ContinuousLinearMap.intervalIntegral_comp_comm
        (PiLp.proj 2 (fun _ : Fin nₚ ↦ ℝ) k : StateVec nₚ →L[ℝ] ℝ) hz_int
  rw [hbd_sum, hcol_sum]
  simp only [W22Function.boundaryTrace, k]
  interval_cases (i.val / nₚ)
  · simp
  · simp only [one_ne_zero, ↓reduceIte]
    rw [hzb]
    simp [smul_eq_mul]
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hzs_eq : w.zs b = w.zs a + ∫ η in a..b, w.zss η := by rw [hzsb]; abel
    rw [hzs_eq]
    simp

private lemma w22_initialTrace_eq {a b : ℝ} (hab : a ≤ b) {nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ)
    (hBd : IsUnit (Bc * boundaryBd a b nₚ))
    (w : W22Function a b nₚ) (hbc : Bc.toEuclideanLin w.boundaryTrace = 0) :
    w.initialTrace =
      -∫ η in a..b, (fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η) := by
  have hcol_int : IntervalIntegrable
      (fun η ↦ (boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_boundaryKernelCol b nₚ (Icc a b)) w.zss
  have hbc_col_int : IntervalIntegrable
      (fun η ↦ Bc.toEuclideanLin ((boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)))
      volume a b :=
    intervalIntegrable_clm_comp Bc.toEuclideanLin.toContinuousLinearMap hcol_int
  have h1 := congrArg Bc.toEuclideanLin (w22_boundaryTrace_eq hab w)
  rw [hbc, map_add, ← toEuclideanLin_mul_apply_pos,
    clm_apply_intervalIntegral Bc hcol_int] at h1
  have h2 := congrArg (Ring.inverse (Bc * boundaryBd a b nₚ)).toEuclideanLin h1
  rw [map_zero, map_add, ← toEuclideanLin_mul_apply_pos,
    Ring.inverse_mul_cancel _ hBd, toEuclideanLin_one_apply,
    clm_apply_intervalIntegral (Ring.inverse (Bc * boundaryBd a b nₚ)) hbc_col_int] at h2
  have hcongr : (∫ η in a..b, (Ring.inverse (Bc * boundaryBd a b nₚ)).toEuclideanLin
      (Bc.toEuclideanLin ((boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)))) =
      ∫ η in a..b, (fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η) := by
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← toEuclideanLin_mul_apply_pos, ← toEuclideanLin_mul_apply_pos]
    rfl
  rw [hcongr] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

/-- **Lemma 6 (Eqs. (23)–(32))**:
For any `x ∈ ℝ^{n_o}` and `z ∈ W^{2,2}[a, b]` satisfying `B_c col(z(a), z(b), z_s(a), z_s(b)) = 0`
with `B_c B_d` invertible, `[x; z] = 𝒫_{I, 0, 0, 0, G₁, G₂} [x; z_{ss}]` and
`[x; z_s] = 𝒫_{I, 0, 0, 0, G₃, G₄} [x; z_{ss}]`. -/
theorem fundamental_identity_state_and_deriv {a b : ℝ} (hab : a ≤ b) {nₒ nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ)
    (hBd : IsUnit (Bc * boundaryBd a b nₚ))
    (x : StateVec nₒ) (w : W22Function a b nₚ)
    (hbc : Bc.toEuclideanLin w.boundaryTrace = 0) :
    WithLp.toLp 2 (x, w.toL2) =
        piOp hab (fundamentalStatePIParams a b nₒ nₚ Bc) (WithLp.toLp 2 (x, w.zss)) ∧
      WithLp.toLp 2 (x, w.zsToL2) =
        piOp hab (fundamentalDerivPIParams a b nₒ nₚ Bc) (WithLp.toLp 2 (x, w.zss)) := by
  have hinit := w22_initialTrace_eq hab Bc hBd w hbc
  have hbf_int : IntervalIntegrable
      (fun η ↦ (fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_fundamentalBf (a := a) (b := b) Bc (Icc a b)) w.zss
  refine ⟨?_, ?_⟩
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change x = (WithLp.ofLp (piOp hab (fundamentalStatePIParams a b nₒ nₚ Bc)
        (WithLp.toLp 2 (x, w.zss)))).1
      rw [piOp_apply_fst, piEvalFst_def]
      simp [fundamentalStatePIParams]
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [w.toL2_ae_eq, piOp_apply_snd_ae hab (fundamentalStatePIParams a b nₒ nₚ Bc)
        (WithLp.toLp 2 (x, w.zss)), ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
      rw [h1, h2]
      simp only [piEvalSnd_def, fundamentalStatePIParams, toEuclideanLin_zero_apply, zero_add,
        add_zero]
      rw [w22_taylor_eq hs.1 hs.2 w, ← rowSelA_initialTrace, hinit, map_neg,
        clm_apply_intervalIntegral (boundaryRowSelA a nₚ s) hbf_int]
      have hba_int : IntervalIntegrable
          (fun η ↦ (fundamentalBa (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η))
          volume a b := by
        have hfn : (fun η ↦ (fundamentalBa (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η)) =
            fun η ↦ -((boundaryRowSelA a nₚ s).toEuclideanLin
              ((fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η))) := by
          ext η; rw [← toEuclideanLin_mul_apply_pos]; simp [fundamentalBa]
        rw [hfn]
        exact (intervalIntegrable_clm_comp
          (boundaryRowSelA a nₚ s).toEuclideanLin.toContinuousLinearMap hbf_int).neg
      have hneg : (-(∫ η in a..b, (boundaryRowSelA a nₚ s).toEuclideanLin
          ((fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)))) =
          ∫ η in a..b, (fundamentalBa (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        rw [← toEuclideanLin_mul_apply_pos]; simp [fundamentalBa]
      rw [hneg, ← intervalIntegral.integral_add_adjacent_intervals
        (hba_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs)))
        (hba_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact hs)))]
      have hlin : (∫ η in a..s, (fundamentalBa (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η)) +
          ∫ η in a..s, (s - η) • w.zss η =
          ∫ η in a..s, (fundamentalG1 (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η) := by
        have hsmul_int : IntervalIntegrable (fun η ↦ (s - η) • w.zss η) volume a s := by
          have hfn : (fun η ↦ (s - η) • w.zss η) =
              fun η ↦ ((s - η) • (1 : Matrix (Fin nₚ) (Fin nₚ) ℝ)).toEuclideanLin (w.zss η) := by
            ext η j; simp [Matrix.toEuclideanLin]
          rw [hfn]
          exact intervalIntegrable_1d_slice_pos le_rfl hs.1 hs.2
            ((continuous_const.sub continuous_id).continuousOn.smul continuousOn_const) w.zss
        rw [← intervalIntegral.integral_add
          (hba_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs))) hsmul_int]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        ext j
        simp [fundamentalG1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [add_right_comm, hlin]
      rfl
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change x = (WithLp.ofLp (piOp hab (fundamentalDerivPIParams a b nₒ nₚ Bc)
        (WithLp.toLp 2 (x, w.zss)))).1
      rw [piOp_apply_fst, piEvalFst_def]
      simp [fundamentalDerivPIParams]
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [w.zsToL2_ae_eq, piOp_apply_snd_ae hab (fundamentalDerivPIParams a b nₒ nₚ Bc)
        (WithLp.toLp 2 (x, w.zss)), ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
      rw [h1, h2]
      simp only [piEvalSnd_def, fundamentalDerivPIParams, toEuclideanLin_zero_apply, zero_add,
        add_zero]
      have hzs_eq : w.zs s = w.zs a + ∫ η in a..s, w.zss η := by
        rw [w22_zs_sub_eq le_rfl hs.1 hs.2 w]; abel
      rw [hzs_eq, ← rowSelB_initialTrace, hinit, map_neg,
        clm_apply_intervalIntegral (boundaryRowSelB nₚ) hbf_int]
      have hbb_int : IntervalIntegrable
          (fun η ↦ (fundamentalBb (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)) volume a b := by
        have hfn : (fun η ↦ (fundamentalBb (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)) =
            fun η ↦ -((boundaryRowSelB nₚ).toEuclideanLin
              ((fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η))) := by
          ext η; rw [← toEuclideanLin_mul_apply_pos]; simp [fundamentalBb]
        rw [hfn]
        exact (intervalIntegrable_clm_comp
          (boundaryRowSelB nₚ).toEuclideanLin.toContinuousLinearMap hbf_int).neg
      have hneg : (-(∫ η in a..b, (boundaryRowSelB nₚ).toEuclideanLin
          ((fundamentalBf (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)))) =
          ∫ η in a..b, (fundamentalBb (a := a) (b := b) Bc η).toEuclideanLin (w.zss η) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        rw [← toEuclideanLin_mul_apply_pos]; simp [fundamentalBb]
      have hz_int : IntervalIntegrable (⇑w.zss) volume a s :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (IntegrableOn.mono_set ((Lp.memLp w.zss).integrable one_le_two)
            Ioc_subset_Icc_self)).mono_set
          (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs))
      rw [hneg, ← intervalIntegral.integral_add_adjacent_intervals
        (hbb_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs)))
        (hbb_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact hs)))]
      have hlin : (∫ η in a..s, (fundamentalBb (a := a) (b := b) Bc η).toEuclideanLin (w.zss η)) +
          ∫ η in a..s, w.zss η =
          ∫ η in a..s, (fundamentalG3 (a := a) (b := b) Bc s η).toEuclideanLin (w.zss η) := by
        rw [← intervalIntegral.integral_add
          (hbb_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs))) hz_int]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        simp [fundamentalG3]
      rw [add_right_comm, hlin]
      rfl

/-- PDE boundary output operator `𝒞 z = C₁ z_b + ∫_a^b (C_a(s) z(s) + C_b(s) z_s(s)) ds ∈ ℝ^{p_p}`
(Eq. (7)). -/
noncomputable def PdeOdeSystem.pdeOutput {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (w : W22Function a b nₚ) : StateVec pₚ :=
  sys.C1.toEuclideanLin w.boundaryTrace +
    ∫ s in a..b, ((sys.Ca s).toEuclideanLin (w.z s) + (sys.Cb s).toEuclideanLin (w.zs s))

theorem PdeOdeSystem.pdeOutput_def {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (w : W22Function a b nₚ) :
    sys.pdeOutput w = sys.C1.toEuclideanLin w.boundaryTrace +
      ∫ s in a..b, ((sys.Ca s).toEuclideanLin (w.z s) + (sys.Cb s).toEuclideanLin (w.zs s)) := by
  rfl

private lemma coupledOpApply_memLp {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (x : StateVec nₒ) (w : W22Function a b nₚ) :
    MemLp (fun s ↦
      (sys.B1 s * sys.L3 * sys.C).toEuclideanLin x +
        (sys.A0 s).toEuclideanLin (w.z s) +
        (sys.A1 s).toEuclideanLin (w.zs s) +
        (sys.A2 s).toEuclideanLin (w.zss s) +
        (sys.B1 s * sys.L4).toEuclideanLin (sys.pdeOutput w))
      2 (volume.restrict (Icc a b)) := by
  have h1 : MemLp (fun s ↦ (sys.B1 s * sys.L3 * sys.C).toEuclideanLin x) 2
      (volume.restrict (Icc a b)) :=
    memLp_continuousOn_Icc (ContinuousOn.clm_apply
      (continuous_toEuclideanCLM_pos.comp_continuousOn
        (continuousOn_matrix_mul
          (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const) continuousOn_const))
      continuousOn_const)
  have h2 : MemLp (fun s ↦ (sys.A0 s).toEuclideanLin (w.z s)) 2
      (volume.restrict (Icc a b)) :=
    memLp_continuousOn_Icc (ContinuousOn.clm_apply
      (continuous_toEuclideanCLM_pos.comp_continuousOn sys.continuousOn_A0) w.continuousOn_z)
  have h3 : MemLp (fun s ↦ (sys.A1 s).toEuclideanLin (w.zs s)) 2
      (volume.restrict (Icc a b)) :=
    memLp_continuousOn_Icc (ContinuousOn.clm_apply
      (continuous_toEuclideanCLM_pos.comp_continuousOn sys.continuousOn_A1) w.continuousOn_zs)
  have h4 : MemLp (fun s ↦ (sys.A2 s).toEuclideanLin (w.zss s)) 2
      (volume.restrict (Icc a b)) := by
    have hop := continuous_toEuclideanCLM_pos.comp_continuousOn sys.continuousOn_A2
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hop
    set C₀ := max C 0
    have hae : AEStronglyMeasurable (fun s ↦ (sys.A2 s).toEuclideanLin (w.zss s))
        (volume.restrict (Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hop.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable w.zss))
    refine ((Lp.memLp w.zss).norm.const_mul C₀).mono hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(sys.A2 s).toEuclideanLin (w.zss s)‖
        ≤ ‖(sys.A2 s).toEuclideanLin.toContinuousLinearMap‖ * ‖w.zss s‖ :=
          (sys.A2 s).toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ ≤ C₀ * ‖w.zss s‖ :=
          mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)
      _ = ‖C₀ * ‖w.zss s‖‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _))]
  have h5 : MemLp (fun s ↦ (sys.B1 s * sys.L4).toEuclideanLin (sys.pdeOutput w)) 2
      (volume.restrict (Icc a b)) :=
    memLp_continuousOn_Icc (ContinuousOn.clm_apply
      (continuous_toEuclideanCLM_pos.comp_continuousOn
        (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const))
      continuousOn_const)
  exact (((h1.add h2).add h3).add h4).add h5

/-- Action of the coupled PDE-ODE generator `\bar{\mathbf{A}}` on `(x, w) ∈ ℝ^{n_o} × W^{2,2}[a, b]`
(Eq. (10)). -/
noncomputable def PdeOdeSystem.coupledOpApply {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (x : StateVec nₒ) (w : W22Function a b nₚ) : CoupledState a b nₒ nₚ :=
  let y := sys.pdeOutput w
  let fst : StateVec nₒ :=
    (sys.A + sys.B * sys.L1 * sys.C).toEuclideanLin x + (sys.B * sys.L2).toEuclideanLin y
  WithLp.toLp 2 (fst, (coupledOpApply_memLp sys x w).toLp _)

theorem PdeOdeSystem.coupledOpApply_fst {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (x : StateVec nₒ) (w : W22Function a b nₚ) :
    (WithLp.ofLp (sys.coupledOpApply x w)).1 =
      (sys.A + sys.B * sys.L1 * sys.C).toEuclideanLin x +
        (sys.B * sys.L2).toEuclideanLin (sys.pdeOutput w) := by rfl

theorem PdeOdeSystem.coupledOpApply_snd_ae {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (x : StateVec nₒ) (w : W22Function a b nₚ) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      (WithLp.ofLp (sys.coupledOpApply x w)).2 s =
        (sys.B1 s * sys.L3 * sys.C).toEuclideanLin x +
          (sys.A0 s).toEuclideanLin (w.z s) +
          (sys.A1 s).toEuclideanLin (w.zs s) +
          (sys.A2 s).toEuclideanLin (w.zss s) +
          (sys.B1 s * sys.L4).toEuclideanLin (sys.pdeOutput w) :=
  (coupledOpApply_memLp sys x w).coeFn_toLp

/-- Boundary output integral kernel `C₃(s) = -C₁ B_d B_f(s) + C₁ E(s)` (Eq. (35)). -/
noncomputable def PdeOdeSystem.boundaryOutputKernel {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    Matrix (Fin pₚ) (Fin nₚ) ℝ :=
  -(sys.C1 * boundaryBd a b nₚ * fundamentalBf (a := a) (b := b) sys.Bc s) +
    sys.C1 * boundaryKernelCol b nₚ s

theorem PdeOdeSystem.boundaryOutputKernel_def {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.boundaryOutputKernel s =
      -(sys.C1 * boundaryBd a b nₚ * fundamentalBf (a := a) (b := b) sys.Bc s) +
        sys.C1 * boundaryKernelCol b nₚ s := by rfl

private lemma continuousOn_boundaryOutputKernel {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (S : Set ℝ) :
    ContinuousOn sys.boundaryOutputKernel S :=
  (continuousOn_matrix_mul continuousOn_const
    (continuousOn_fundamentalBf (a := a) (b := b) sys.Bc S)).neg.add
    (continuousOn_matrix_mul continuousOn_const (continuousOn_boundaryKernelCol b nₚ S))

private def PdeOdeSystem.coupledLeftStatePIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := sys.A + sys.B * sys.L1 * sys.C
  Q1 := fun s ↦ sys.B * sys.L2 * sys.Ca s
  Q2 := fun s ↦ sys.B1 s * sys.L3 * sys.C
  S := sys.A0
  R1 := fun s η ↦ sys.B1 s * sys.L4 * sys.Ca η
  R2 := fun s η ↦ sys.B1 s * sys.L4 * sys.Ca η
  continuousOn_Q1 := continuousOn_matrix_mul continuousOn_const sys.continuousOn_Ca
  continuousOn_Q2 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const) continuousOn_const
  continuousOn_S := sys.continuousOn_A0
  continuousOn_R1 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      (sys.continuousOn_Ca.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2))
  continuousOn_R2 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      (sys.continuousOn_Ca.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2))

private def PdeOdeSystem.coupledLeftDerivPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := 0
  Q1 := fun s ↦ sys.B * sys.L2 * sys.Cb s
  Q2 := fun _ ↦ 0
  S := sys.A1
  R1 := fun s η ↦ sys.B1 s * sys.L4 * sys.Cb η
  R2 := fun s η ↦ sys.B1 s * sys.L4 * sys.Cb η
  continuousOn_Q1 := continuousOn_matrix_mul continuousOn_const sys.continuousOn_Cb
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := sys.continuousOn_A1
  continuousOn_R1 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      (sys.continuousOn_Cb.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2))
  continuousOn_R2 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      (sys.continuousOn_Cb.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2))

private noncomputable def PdeOdeSystem.coupledDirectPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := 0
  Q1 := fun s ↦ sys.B * sys.L2 * sys.boundaryOutputKernel s
  Q2 := fun _ ↦ 0
  S := sys.A2
  R1 := fun s η ↦ sys.B1 s * sys.L4 * sys.boundaryOutputKernel η
  R2 := fun s η ↦ sys.B1 s * sys.L4 * sys.boundaryOutputKernel η
  continuousOn_Q1 :=
    continuousOn_matrix_mul continuousOn_const (continuousOn_boundaryOutputKernel sys _)
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := sys.continuousOn_A2
  continuousOn_R1 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      ((continuousOn_boundaryOutputKernel sys (Icc a b)).comp continuousOn_snd
        (fun _ hp ↦ (mem_prod.mp hp).2))
  continuousOn_R2 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul
        (sys.continuousOn_B1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
        continuousOn_const)
      ((continuousOn_boundaryOutputKernel sys (Icc a b)).comp continuousOn_snd
        (fun _ hp ↦ (mem_prod.mp hp).2))

private def PdeOdeSystem.literalLeftStatePIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := sys.A + sys.B * sys.L1 * sys.C
  Q1 := fun s ↦ sys.B * sys.L2 * sys.Ca s
  Q2 := fun s ↦ sys.B1 s * sys.L3 * sys.C
  S := fun s ↦ sys.A0 s + sys.B1 s * sys.L4 * sys.Ca s
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 := continuousOn_matrix_mul continuousOn_const sys.continuousOn_Ca
  continuousOn_Q2 :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const) continuousOn_const
  continuousOn_S :=
    sys.continuousOn_A0.add
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const) sys.continuousOn_Ca)
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

private def PdeOdeSystem.literalLeftDerivPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := 0
  Q1 := fun s ↦ sys.B * sys.L2 * sys.Cb s
  Q2 := fun _ ↦ 0
  S := fun s ↦ sys.A1 s + sys.B1 s * sys.L4 * sys.Cb s
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 := continuousOn_matrix_mul continuousOn_const sys.continuousOn_Cb
  continuousOn_Q2 := continuousOn_const
  continuousOn_S :=
    sys.continuousOn_A1.add
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const) sys.continuousOn_Cb)
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

private noncomputable def PdeOdeSystem.literalDirectPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ where
  P := 0
  Q1 := fun s ↦ sys.B * sys.L2 * sys.boundaryOutputKernel s
  Q2 := fun _ ↦ 0
  S := fun s ↦ sys.A2 s + sys.B1 s * sys.L4 * sys.boundaryOutputKernel s
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 :=
    continuousOn_matrix_mul continuousOn_const (continuousOn_boundaryOutputKernel sys _)
  continuousOn_Q2 := continuousOn_const
  continuousOn_S :=
    sys.continuousOn_A2.add
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul sys.continuousOn_B1 continuousOn_const)
        (continuousOn_boundaryOutputKernel sys _))
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

/-- Literal parameter tuple written in Lemma 7 (`ifacconf.tex:674-686` and Appendix A, Eq. (56))
placing `B₁(s) L₄ C_a(s)`, `B₁(s) L₄ C_b(s)`, and `B₁(s) L₄ C₃(s)` into pointwise `S`/`Y` blocks
rather than integral kernels `R₁ = R₂`. Matches `coupledPIParams` when `B₁ L₄ = 0`. -/
noncomputable def PdeOdeSystem.literalCoupledPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ :=
  piCompose a b sys.literalLeftStatePIParams (fundamentalStatePIParams a b nₒ nₚ sys.Bc) +
    piCompose a b sys.literalLeftDerivPIParams (fundamentalDerivPIParams a b nₒ nₚ sys.Bc) +
    sys.literalDirectPIParams

/-- Fundamental partial integral operator parameters `{U, V₁, V₂, Y, W₁, W₂}` representing the
coupled PDE-ODE system `\bar{\mathbf{A}}` on `(x, z_{ss})` (repaired Lemma 7, moving the
`B₁(s) L₄ 𝒞 z` feedback terms into the integral kernels `R₁, R₂`). -/
noncomputable def PdeOdeSystem.coupledPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) : PIParams a b nₒ nₚ :=
  piCompose a b sys.coupledLeftStatePIParams (fundamentalStatePIParams a b nₒ nₚ sys.Bc) +
    piCompose a b sys.coupledLeftDerivPIParams (fundamentalDerivPIParams a b nₒ nₚ sys.Bc) +
    sys.coupledDirectPIParams

@[simp]
theorem PdeOdeSystem.coupledPIParams_P {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) :
    sys.coupledPIParams.P = sys.A + sys.B * sys.L1 * sys.C := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.coupledPIParams_Q1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.coupledPIParams.Q1 s =
      matrixIntervalIntegral s b
          (fun η ↦ (sys.B * sys.L2 * sys.Ca η) *
            fundamentalG1 (a := a) (b := b) sys.Bc η s) +
        matrixIntervalIntegral a s
          (fun η ↦ (sys.B * sys.L2 * sys.Ca η) *
            fundamentalG2 (a := a) (b := b) sys.Bc η s) +
        (matrixIntervalIntegral s b
            (fun η ↦ (sys.B * sys.L2 * sys.Cb η) *
              fundamentalG3 (a := a) (b := b) sys.Bc η s) +
          matrixIntervalIntegral a s
            (fun η ↦ (sys.B * sys.L2 * sys.Cb η) *
              fundamentalG4 (a := a) (b := b) sys.Bc η s)) +
        sys.B * sys.L2 * sys.boundaryOutputKernel s := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.coupledPIParams_Q2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.coupledPIParams.Q2 s = sys.B1 s * sys.L3 * sys.C := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.coupledPIParams_S {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.coupledPIParams.S s = sys.A2 s := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.coupledPIParams_R1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s η : ℝ) :
    sys.coupledPIParams.R1 s η =
      sys.A0 s * fundamentalG1 (a := a) (b := b) sys.Bc s η +
        matrixIntervalIntegral a η
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG2 (a := a) (b := b) sys.Bc θ η) +
        matrixIntervalIntegral η s
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG1 (a := a) (b := b) sys.Bc θ η) +
        matrixIntervalIntegral s b
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG1 (a := a) (b := b) sys.Bc θ η) +
        (sys.A1 s * fundamentalG3 (a := a) (b := b) sys.Bc s η +
          matrixIntervalIntegral a η
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG4 (a := a) (b := b) sys.Bc θ η) +
          matrixIntervalIntegral η s
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG3 (a := a) (b := b) sys.Bc θ η) +
          matrixIntervalIntegral s b
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG3 (a := a) (b := b) sys.Bc θ η)) +
        sys.B1 s * sys.L4 * sys.boundaryOutputKernel η := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.coupledPIParams_R2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s η : ℝ) :
    sys.coupledPIParams.R2 s η =
      sys.A0 s * fundamentalG2 (a := a) (b := b) sys.Bc s η +
        matrixIntervalIntegral a s
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG2 (a := a) (b := b) sys.Bc θ η) +
        matrixIntervalIntegral s η
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG2 (a := a) (b := b) sys.Bc θ η) +
        matrixIntervalIntegral η b
          (fun θ ↦ (sys.B1 s * sys.L4 * sys.Ca θ) *
            fundamentalG1 (a := a) (b := b) sys.Bc θ η) +
        (sys.A1 s * fundamentalG4 (a := a) (b := b) sys.Bc s η +
          matrixIntervalIntegral a s
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG4 (a := a) (b := b) sys.Bc θ η) +
          matrixIntervalIntegral s η
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG4 (a := a) (b := b) sys.Bc θ η) +
          matrixIntervalIntegral η b
            (fun θ ↦ (sys.B1 s * sys.L4 * sys.Cb θ) *
              fundamentalG3 (a := a) (b := b) sys.Bc θ η)) +
        sys.B1 s * sys.L4 * sys.boundaryOutputKernel η := by
  simp [PdeOdeSystem.coupledPIParams, PdeOdeSystem.coupledLeftStatePIParams,
    PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_P {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) :
    sys.literalCoupledPIParams.P = sys.A + sys.B * sys.L1 * sys.C := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_Q1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.literalCoupledPIParams.Q1 s =
      matrixIntervalIntegral s b
          (fun η ↦ (sys.B * sys.L2 * sys.Ca η) *
            fundamentalG1 (a := a) (b := b) sys.Bc η s) +
        matrixIntervalIntegral a s
          (fun η ↦ (sys.B * sys.L2 * sys.Ca η) *
            fundamentalG2 (a := a) (b := b) sys.Bc η s) +
        (matrixIntervalIntegral s b
            (fun η ↦ (sys.B * sys.L2 * sys.Cb η) *
              fundamentalG3 (a := a) (b := b) sys.Bc η s) +
          matrixIntervalIntegral a s
            (fun η ↦ (sys.B * sys.L2 * sys.Cb η) *
              fundamentalG4 (a := a) (b := b) sys.Bc η s)) +
        sys.B * sys.L2 * sys.boundaryOutputKernel s := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_Q2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.literalCoupledPIParams.Q2 s = sys.B1 s * sys.L3 * sys.C := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_S {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s : ℝ) :
    sys.literalCoupledPIParams.S s =
      sys.A2 s + sys.B1 s * sys.L4 * sys.boundaryOutputKernel s := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_R1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s η : ℝ) :
    sys.literalCoupledPIParams.R1 s η =
      (sys.A0 s + sys.B1 s * sys.L4 * sys.Ca s) *
          fundamentalG1 (a := a) (b := b) sys.Bc s η +
        (sys.A1 s + sys.B1 s * sys.L4 * sys.Cb s) *
          fundamentalG3 (a := a) (b := b) sys.Bc s η := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

@[simp]
theorem PdeOdeSystem.literalCoupledPIParams_R2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (s η : ℝ) :
    sys.literalCoupledPIParams.R2 s η =
      (sys.A0 s + sys.B1 s * sys.L4 * sys.Ca s) *
          fundamentalG2 (a := a) (b := b) sys.Bc s η +
        (sys.A1 s + sys.B1 s * sys.L4 * sys.Cb s) *
          fundamentalG4 (a := a) (b := b) sys.Bc s η := by
  simp [PdeOdeSystem.literalCoupledPIParams, PdeOdeSystem.literalLeftStatePIParams,
    PdeOdeSystem.literalLeftDerivPIParams, PdeOdeSystem.literalDirectPIParams]

private lemma c1_boundaryTrace_eq {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (w : W22Function a b nₚ) (hbc : sys.Bc.toEuclideanLin w.boundaryTrace = 0) :
    sys.C1.toEuclideanLin w.boundaryTrace =
      ∫ η in a..b, (sys.boundaryOutputKernel η).toEuclideanLin (w.zss η) := by
  have hcol_int : IntervalIntegrable
      (fun η ↦ (boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_boundaryKernelCol b nₚ (Icc a b)) w.zss
  have hbf_int : IntervalIntegrable
      (fun η ↦ (fundamentalBf (a := a) (b := b) sys.Bc η).toEuclideanLin (w.zss η)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_fundamentalBf (a := a) (b := b) sys.Bc (Icc a b)) w.zss
  have h1_int : IntervalIntegrable
      (fun η ↦ -((sys.C1 * boundaryBd a b nₚ).toEuclideanLin
        ((fundamentalBf (a := a) (b := b) sys.Bc η).toEuclideanLin (w.zss η)))) volume a b :=
    (intervalIntegrable_clm_comp
      (sys.C1 * boundaryBd a b nₚ).toEuclideanLin.toContinuousLinearMap hbf_int).neg
  have h2_int : IntervalIntegrable
      (fun η ↦ sys.C1.toEuclideanLin
        ((boundaryKernelCol b nₚ η).toEuclideanLin (w.zss η))) volume a b :=
    intervalIntegrable_clm_comp sys.C1.toEuclideanLin.toContinuousLinearMap hcol_int
  rw [w22_boundaryTrace_eq hab w, map_add, ← toEuclideanLin_mul_apply_pos,
    w22_initialTrace_eq hab sys.Bc hBd w hbc, map_neg,
    clm_apply_intervalIntegral (sys.C1 * boundaryBd a b nₚ) hbf_int,
    clm_apply_intervalIntegral sys.C1 hcol_int,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add h1_int h2_int]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [← toEuclideanLin_mul_apply_pos, ← toEuclideanLin_mul_apply_pos,
    PdeOdeSystem.boundaryOutputKernel, toEuclideanLin_add_apply_pos, toEuclideanLin_neg_apply,
    Matrix.mul_assoc]

/-- **Lemma 7 (Eqs. (33)–(35), repaired)**:
For any `x ∈ ℝ^{n_o}` and `z ∈ W^{2,2}[a, b]` satisfying `B_c col(z(a), z(b), z_s(a), z_s(b)) = 0`
with `B_c B_d` invertible,
`\bar{\mathbf{A}} [x; z] = 𝒫_{U, V₁, V₂, Y, W₁, W₂} [x; z_{ss}]`. -/
theorem coupled_fundamental_representation {a b : ℝ} (hab : a ≤ b)
    {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (x : StateVec nₒ) (w : W22Function a b nₚ)
    (hbc : sys.Bc.toEuclideanLin w.boundaryTrace = 0) :
    sys.coupledOpApply x w =
      piOp hab sys.coupledPIParams (WithLp.toLp 2 (x, w.zss)) := by
  obtain ⟨hstate, hderiv⟩ := fundamental_identity_state_and_deriv hab sys.Bc hBd x w hbc
  have hdecomp : piOp hab sys.coupledPIParams (WithLp.toLp 2 (x, w.zss)) =
      piOp hab sys.coupledLeftStatePIParams (WithLp.toLp 2 (x, w.toL2)) +
        piOp hab sys.coupledLeftDerivPIParams (WithLp.toLp 2 (x, w.zsToL2)) +
        piOp hab sys.coupledDirectPIParams (WithLp.toLp 2 (x, w.zss)) := by
    simp only [PdeOdeSystem.coupledPIParams, piOp_add, add_apply]
    rw [← piOp_comp, ← piOp_comp]
    simp only [ContinuousLinearMap.comp_apply, ← hstate, ← hderiv]
  rw [hdecomp]
  have hc1 := c1_boundaryTrace_eq hab sys hBd w hbc
  have hy_eq : sys.pdeOutput w =
      (∫ s in a..b, (sys.Ca s).toEuclideanLin (w.toL2 s)) +
        (∫ s in a..b, (sys.Cb s).toEuclideanLin (w.zsToL2 s)) +
        ∫ s in a..b, (sys.boundaryOutputKernel s).toEuclideanLin (w.zss s) := by
    simp only [PdeOdeSystem.pdeOutput, hc1]
    have hi_ca : IntervalIntegrable (fun s ↦ (sys.Ca s).toEuclideanLin (w.z s)) volume a b :=
      (ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn sys.continuousOn_Ca)
        w.continuousOn_z).intervalIntegrable_of_Icc hab
    have hi_cb : IntervalIntegrable (fun s ↦ (sys.Cb s).toEuclideanLin (w.zs s)) volume a b :=
      (ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn sys.continuousOn_Cb)
        w.continuousOn_zs).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hi_ca hi_cb]
    have h1 : (∫ s in a..b, (sys.Ca s).toEuclideanLin (w.z s)) =
        ∫ s in a..b, (sys.Ca s).toEuclideanLin (w.toL2 s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := w.toL2_ae_eq
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs hs_uIoc
      rw [uIoc_of_le hab] at hs_uIoc
      rw [hs (Ioc_subset_Icc_self hs_uIoc)]
    have h2 : (∫ s in a..b, (sys.Cb s).toEuclideanLin (w.zs s)) =
        ∫ s in a..b, (sys.Cb s).toEuclideanLin (w.zsToL2 s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := w.zsToL2_ae_eq
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs hs_uIoc
      rw [uIoc_of_le hab] at hs_uIoc
      rw [hs (Ioc_subset_Icc_self hs_uIoc)]
    rw [h1, h2]
    abel
  have hi1 : IntervalIntegrable (fun s ↦ (sys.Ca s).toEuclideanLin (w.toL2 s)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl sys.continuousOn_Ca w.toL2
  have hi2 : IntervalIntegrable (fun s ↦ (sys.Cb s).toEuclideanLin (w.zsToL2 s)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl sys.continuousOn_Cb w.zsToL2
  have hi3 : IntervalIntegrable
      (fun s ↦ (sys.boundaryOutputKernel s).toEuclideanLin (w.zss s)) volume a b :=
    intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_boundaryOutputKernel sys (Icc a b)) w.zss
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [PdeOdeSystem.coupledOpApply, WithLp.ofLp_add, Prod.fst_add, piOp_apply_fst,
      piEvalFst_def, PdeOdeSystem.coupledLeftStatePIParams, PdeOdeSystem.coupledLeftDerivPIParams,
      PdeOdeSystem.coupledDirectPIParams, toEuclideanLin_zero_apply, hy_eq, map_add]
    rw [clm_apply_intervalIntegral (sys.B * sys.L2) hi1,
      clm_apply_intervalIntegral (sys.B * sys.L2) hi2,
      clm_apply_intervalIntegral (sys.B * sys.L2) hi3]
    have hc1' : (∫ s in a..b, (sys.B * sys.L2).toEuclideanLin
          ((sys.Ca s).toEuclideanLin (w.toL2 s))) =
        ∫ s in a..b, (sys.B * sys.L2 * sys.Ca s).toEuclideanLin (w.toL2 s) :=
      intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply_pos _ _ _).symm
    have hc2' : (∫ s in a..b, (sys.B * sys.L2).toEuclideanLin
          ((sys.Cb s).toEuclideanLin (w.zsToL2 s))) =
        ∫ s in a..b, (sys.B * sys.L2 * sys.Cb s).toEuclideanLin (w.zsToL2 s) :=
      intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply_pos _ _ _).symm
    have hc3' : (∫ s in a..b, (sys.B * sys.L2).toEuclideanLin
        ((sys.boundaryOutputKernel s).toEuclideanLin (w.zss s))) =
        ∫ s in a..b, (sys.B * sys.L2 * sys.boundaryOutputKernel s).toEuclideanLin (w.zss s) :=
      intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply_pos _ _ _).symm
    rw [hc1', hc2', hc3']
    abel
  · refine Lp.ext_iff.mpr ?_
    have hae1 := piOp_apply_snd_ae hab sys.coupledLeftStatePIParams (WithLp.toLp 2 (x, w.toL2))
    have hae2 := piOp_apply_snd_ae hab sys.coupledLeftDerivPIParams (WithLp.toLp 2 (x, w.zsToL2))
    have hae3 := piOp_apply_snd_ae hab sys.coupledDirectPIParams (WithLp.toLp 2 (x, w.zss))
    have hae_sum := Lp.coeFn_add
      ((piOp hab sys.coupledLeftStatePIParams (WithLp.toLp 2 (x, w.toL2))).ofLp.2 +
        (piOp hab sys.coupledLeftDerivPIParams (WithLp.toLp 2 (x, w.zsToL2))).ofLp.2)
      (piOp hab sys.coupledDirectPIParams (WithLp.toLp 2 (x, w.zss))).ofLp.2
    have hae_sum12 := Lp.coeFn_add
      (piOp hab sys.coupledLeftStatePIParams (WithLp.toLp 2 (x, w.toL2))).ofLp.2
      (piOp hab sys.coupledLeftDerivPIParams (WithLp.toLp 2 (x, w.zsToL2))).ofLp.2
    have hae_lhs := (coupledOpApply_memLp sys x w).coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae1, hae2, hae3, hae_sum, hae_sum12,
      hae_lhs, w.toL2_ae_eq, w.zsToL2_ae_eq] with s hs h1 h2 h3 hs123 hs12 hlhs hw hwzs
    simp only [WithLp.ofLp_add, Prod.snd_add, Pi.add_apply] at hs123 hs12 ⊢
    dsimp only [PdeOdeSystem.coupledOpApply]
    rw [hs123, hs12, h1, h2, h3, hlhs]
    simp only [piEvalSnd_def, PdeOdeSystem.coupledLeftStatePIParams,
      PdeOdeSystem.coupledLeftDerivPIParams, PdeOdeSystem.coupledDirectPIParams,
      toEuclideanLin_zero_apply, zero_add, hy_eq, map_add]
    have hi1_s : IntervalIntegrable
        (fun η ↦ (sys.B1 s * sys.L4).toEuclideanLin ((sys.Ca η).toEuclideanLin (w.toL2 η)))
        volume a b :=
      intervalIntegrable_clm_comp (sys.B1 s * sys.L4).toEuclideanLin.toContinuousLinearMap hi1
    have hi2_s : IntervalIntegrable
        (fun η ↦ (sys.B1 s * sys.L4).toEuclideanLin ((sys.Cb η).toEuclideanLin (w.zsToL2 η)))
        volume a b :=
      intervalIntegrable_clm_comp (sys.B1 s * sys.L4).toEuclideanLin.toContinuousLinearMap hi2
    have hi3_s : IntervalIntegrable
        (fun η ↦ (sys.B1 s * sys.L4).toEuclideanLin
          ((sys.boundaryOutputKernel η).toEuclideanLin (w.zss η))) volume a b :=
      intervalIntegrable_clm_comp (sys.B1 s * sys.L4).toEuclideanLin.toContinuousLinearMap hi3
    have h_sub_l := uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs)
    have h_sub_r := uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact hs)
    rw [clm_apply_intervalIntegral (sys.B1 s * sys.L4) hi1,
      clm_apply_intervalIntegral (sys.B1 s * sys.L4) hi2,
      clm_apply_intervalIntegral (sys.B1 s * sys.L4) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1_s.mono_set h_sub_l)
        (hi1_s.mono_set h_sub_r),
      ← intervalIntegral.integral_add_adjacent_intervals (hi2_s.mono_set h_sub_l)
        (hi2_s.mono_set h_sub_r),
      ← intervalIntegral.integral_add_adjacent_intervals (hi3_s.mono_set h_sub_l)
        (hi3_s.mono_set h_sub_r)]
    simp_rw [← toEuclideanLin_mul_apply_pos]
    rw [hw, hwzs]
    abel

end

end Papers.arxiv_1812_07186
