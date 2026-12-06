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

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import Papers.arxiv_1812_07186.ErrataCounterexamples
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Concrete Unbounded Coupled PDE-ODE Semigroup Witness for Theorem 10

Constructs an explicit, non-degenerate, unbounded strongly continuous semigroup
`dirichletCoupledWitnessSemigroup` on `CoupledState 0 1 1 1 = ℝ¹ × L₂¹[0, 1]` whose generator is
exact `dirichletCoupledWitnessSystem.coupledOpApply` on `W^{2,2}([0, 1]) ∩ H¹₀(0, 1)`, and
proves that all hypotheses of Theorem 10 (`exponential_stability_of_lmi` and
`exponential_stability_of_lmi_wkp`) are jointly satisfied.

The system is:
`\dot{x} = -3 x + (1/2) ∫₀¹ z(s) ds`,
`z_t = (1/2) x - z + z_{ss}`, `z(0) = z(1) = 0`.

## Main declarations

- `dirichletCoupledWitnessSystem`: concrete Dirichlet-coupled reaction-diffusion PDE-ODE system.
- `dirichletCoupledWitnessSemigroup`: genuine unbounded `StronglyContinuousSemigroup` built via
  `TauCeti.PDE.dirichletSemigroupL2`, `ofBounded`, `prodL2`, `similar`, and bounded perturbation
  `exists_generator_eq_vadd`.
- `dirichletCoupledWitnessSemigroup_generator`: proves domain regularity `W^{2,2}((0, 1))` with
  Dirichlet trace `dirichletBC1 z_b = 0` and exact generator agreement with `coupledOpApply`.
- `witness_pos_cone`, `witness_deriv_cone`: explicit LMI feasibility certificates in `\Phi_{0, 2}`
  for `K = identityPIParams 0 1 1 1` and `ε = 1 / 2`.
- `dirichletCoupledWitnessSemigroup_stable`: unconditional Theorem 10 exponential stability of the
  concrete witness semigroup.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

public section

private lemma witness_integral_const_mul_id (c u v : ℝ) :
    (∫ x in u..v, c * x) = c * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]

private lemma witness_integral_mul_const_id (c u v : ℝ) :
    (∫ x in u..v, x * c) = c * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_mul_const, integral_id, mul_comm]

private lemma witness_integral_const_mul_sq (c u v : ℝ) :
    (∫ x in u..v, c * x ^ 2) = c * ((v ^ 3 - u ^ 3) / 3) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma witness_integral_mul_const_sq (c u v : ℝ) :
    (∫ x in u..v, x ^ 2 * c) = c * ((v ^ 3 - u ^ 3) / 3) := by
  rw [intervalIntegral.integral_mul_const, integral_pow, mul_comm]
  norm_num

private lemma witness_integral_xa_bx (a b u v : ℝ) :
    (∫ x in u..v, x * a * (b * x)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * (b * x)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_integral_xa_xb (a b u v : ℝ) :
    (∫ x in u..v, x * a * (x * b)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * (x * b)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_integral_ax_bx (a b u v : ℝ) :
    (∫ x in u..v, a * x * (b * x)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * (b * x)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_integral_ax_xb (a b u v : ℝ) :
    (∫ x in u..v, a * x * (x * b)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * (x * b)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_integral_xax (a u v : ℝ) :
    (∫ x in u..v, x * a * x) = a * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * x) = fun x ↦ a * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_integral_axx (a u v : ℝ) :
    (∫ x in u..v, a * x * x) = a * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * x) = fun x ↦ a * x ^ 2 := by funext x; ring
  rw [h, witness_integral_const_mul_sq]

private lemma witness_toEuclideanLin_zero {p q : ℕ} (v : StateVec q) :
    (0 : Matrix (Fin p) (Fin q) ℝ).toEuclideanLin v = 0 := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma witness_toEuclideanLin_one {p : ℕ} (v : StateVec p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Unit open interval `(0, 1) ⊆ ℝ` used for the Dirichlet Laplacian semigroup. -/
abbrev unitIntervalOpen : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Scalar-to-`ℝ¹` continuous linear equivalence `ℝ ≃L[ℝ] StateVec 1`. -/
noncomputable def scalarToStateVec1Equiv : ℝ ≃L[ℝ] StateVec 1 :=
  { toFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
    invFun := fun v ↦ v.ofLp 0
    map_add' := fun x y ↦ by ext i; fin_cases i; simp
    map_smul' := fun c x ↦ by ext i; fin_cases i; simp
    left_inv := fun _ ↦ rfl
    right_inv := fun v ↦ by ext i; fin_cases i; rfl
    continuous_toFun :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ : Fin 1 ↦ (continuous_id : Continuous fun r : ℝ ↦ r))
    continuous_invFun :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : StateVec 1 →L[ℝ] ℝ).continuous }

private lemma scalarToStateVec1Equiv_apply (r : ℝ) :
    scalarToStateVec1Equiv r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) := rfl

private lemma scalarToStateVec1Equiv_symm_apply (v : StateVec 1) :
    scalarToStateVec1Equiv.symm v = v.ofLp 0 := rfl

private lemma ae_of_measure_eq {α : Type*} {m : MeasurableSpace α} {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) {p : α → Prop} (hp : ∀ᵐ x ∂μ₁, p x) : ∀ᵐ x ∂μ₂, p x :=
  h ▸ hp

private lemma restrict_unitOpen_eq_Icc :
    (volume : Measure ℝ).restrict (unitIntervalOpen : Set ℝ) =
      volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private lemma eLpNorm_congr_measure_witness {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure ℝ} (h : μ = ν) (f : ℝ → E) :
    eLpNorm f 2 μ = eLpNorm f 2 ν := by
  subst h
  rfl

private lemma memLp_toStateVec1_witness
    (f : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) :
    MemLp (fun s ↦ scalarToStateVec1Equiv (f s)) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [← restrict_unitOpen_eq_Icc]
  exact scalarToStateVec1Equiv.toContinuousLinearMap.comp_memLp' (Lp.memLp f)

private lemma memLp_ofStateVec1_witness (g : L2State 0 1 1) :
    MemLp (fun s ↦ scalarToStateVec1Equiv.symm (g s)) 2
      (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  rw [restrict_unitOpen_eq_Icc]
  exact scalarToStateVec1Equiv.symm.toContinuousLinearMap.comp_memLp' (Lp.memLp g)

private noncomputable def scalarL2ToL2State1Fwd :
    Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) →L[ℝ] L2State 0 1 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_toStateVec1_witness f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_toStateVec1_witness (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_toStateVec1_witness f₁).toLp _)
            ((memLp_toStateVec1_witness f₂).toLp _),
          (memLp_toStateVec1_witness f₁).coeFn_toLp,
          (memLp_toStateVec1_witness f₂).coeFn_toLp,
          ae_of_measure_eq restrict_unitOpen_eq_Icc (Lp.coeFn_add f₁ f₂)] with
          s h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, map_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_toStateVec1_witness (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_toStateVec1_witness f).toLp _),
          (memLp_toStateVec1_witness f).coeFn_toLp,
          ae_of_measure_eq restrict_unitOpen_eq_Icc (Lp.coeFn_smul c f)] with
          s h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, map_smul] }
    1 fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm (((memLp_toStateVec1_witness f).toLp _) : ℝ → StateVec 1) 2
          (volume.restrict (Icc (0 : ℝ) 1)) ≤
          eLpNorm (f : ℝ → ℝ) 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := by
        rw [eLpNorm_congr_measure_witness restrict_unitOpen_eq_Icc.symm
          (((memLp_toStateVec1_witness f).toLp _) : ℝ → StateVec 1)]
        have haesm : AEStronglyMeasurable
            (((memLp_toStateVec1_witness f).toLp _) : ℝ → StateVec 1)
            (volume.restrict (unitIntervalOpen : Set ℝ)) := by
          convert Lp.aestronglyMeasurable ((memLp_toStateVec1_witness f).toLp _) using 1
          exact restrict_unitOpen_eq_Icc
        refine eLpNorm_mono_ae haesm ?_
        filter_upwards [ae_of_measure_eq restrict_unitOpen_eq_Icc.symm
          (memLp_toStateVec1_witness f).coeFn_toLp] with s hs
        rw [hs, PiLp.norm_eq_of_L2]
        simp [scalarToStateVec1Equiv_apply, Real.sqrt_sq_eq_abs]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle

private noncomputable def scalarL2ToL2State1Bwd :
    L2State 0 1 1 →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_ofStateVec1_witness g).toLp _
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_ofStateVec1_witness (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_ofStateVec1_witness g₁).toLp _)
            ((memLp_ofStateVec1_witness g₂).toLp _),
          (memLp_ofStateVec1_witness g₁).coeFn_toLp,
          (memLp_ofStateVec1_witness g₂).coeFn_toLp,
          ae_of_measure_eq restrict_unitOpen_eq_Icc.symm (Lp.coeFn_add g₁ g₂)] with
          s h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, map_add]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_ofStateVec1_witness (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_ofStateVec1_witness g).toLp _),
          (memLp_ofStateVec1_witness g).coeFn_toLp,
          ae_of_measure_eq restrict_unitOpen_eq_Icc.symm (Lp.coeFn_smul c g)] with
          s h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4, map_smul] }
    1 fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm (((memLp_ofStateVec1_witness g).toLp _) : ℝ → ℝ) 2
          (volume.restrict (unitIntervalOpen : Set ℝ)) ≤
          eLpNorm (g : ℝ → StateVec 1) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
        rw [eLpNorm_congr_measure_witness restrict_unitOpen_eq_Icc
          (((memLp_ofStateVec1_witness g).toLp _) : ℝ → ℝ)]
        have haesm : AEStronglyMeasurable
            (((memLp_ofStateVec1_witness g).toLp _) : ℝ → ℝ)
            (volume.restrict (Icc (0 : ℝ) 1)) := by
          convert Lp.aestronglyMeasurable ((memLp_ofStateVec1_witness g).toLp _) using 1
          exact restrict_unitOpen_eq_Icc.symm
        refine eLpNorm_mono_ae haesm ?_
        filter_upwards [ae_of_measure_eq restrict_unitOpen_eq_Icc
          (memLp_ofStateVec1_witness g).coeFn_toLp] with s hs
        rw [hs, PiLp.norm_eq_of_L2]
        rw [scalarToStateVec1Equiv_symm_apply]
        simp [Real.sqrt_sq_eq_abs]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hle

/-- Continuous linear equivalence between scalar `L₂(0, 1)` and `L2State 0 1 1`. -/
noncomputable def scalarL2ToL2State1Equiv :
    Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) ≃L[ℝ] L2State 0 1 1 :=
  ContinuousLinearEquiv.equivOfInverse scalarL2ToL2State1Fwd scalarL2ToL2State1Bwd
    (fun f ↦ Lp.ext <| by
      have h1 : (scalarL2ToL2State1Bwd (scalarL2ToL2State1Fwd f) : ℝ → ℝ) =ᵐ[
          volume.restrict (unitIntervalOpen : Set ℝ)]
          fun s ↦ scalarToStateVec1Equiv.symm ((scalarL2ToL2State1Fwd f) s) :=
        (memLp_ofStateVec1_witness (scalarL2ToL2State1Fwd f)).coeFn_toLp
      have h2 : (scalarL2ToL2State1Fwd f : ℝ → StateVec 1) =ᵐ[
          volume.restrict (unitIntervalOpen : Set ℝ)]
          fun s ↦ scalarToStateVec1Equiv (f s) :=
        ae_of_measure_eq restrict_unitOpen_eq_Icc.symm
          (memLp_toStateVec1_witness f).coeFn_toLp
      filter_upwards [h1, h2] with s hs1 hs2
      rw [hs1, hs2]
      exact scalarToStateVec1Equiv.left_inv (f s))
    (fun g ↦ Lp.ext <| by
      have h1 : (scalarL2ToL2State1Fwd (scalarL2ToL2State1Bwd g) : ℝ → StateVec 1) =ᵐ[
          volume.restrict (Icc (0 : ℝ) 1)]
          fun s ↦ scalarToStateVec1Equiv ((scalarL2ToL2State1Bwd g) s) :=
        (memLp_toStateVec1_witness (scalarL2ToL2State1Bwd g)).coeFn_toLp
      have h2 : (scalarL2ToL2State1Bwd g : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun s ↦ scalarToStateVec1Equiv.symm (g s) :=
        ae_of_measure_eq restrict_unitOpen_eq_Icc
          (memLp_ofStateVec1_witness g).coeFn_toLp
      filter_upwards [h1, h2] with s hs1 hs2
      rw [hs1, hs2]
      exact scalarToStateVec1Equiv.right_inv (g s))

private lemma scalarL2ToL2State1Equiv_ae
    (f : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) :
    (scalarL2ToL2State1Equiv f : ℝ → StateVec 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f s) :=
  (memLp_toStateVec1_witness f).coeFn_toLp

private lemma scalarL2ToL2State1Equiv_symm_ae (g : L2State 0 1 1) :
    (scalarL2ToL2State1Equiv.symm g : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun s ↦ (g s).ofLp 0 :=
  (memLp_ofStateVec1_witness g).coeFn_toLp

/-- Coupled state-space continuous linear equivalence from scalar `ℝ × L₂(0, 1)` to
`CoupledState 0 1 1 1`. -/
noncomputable def coupledWitnessEquiv :
    WithLp 2 (ℝ × Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) ≃L[ℝ]
      CoupledState 0 1 1 1 :=
  let eProd := scalarToStateVec1Equiv.prodCongr scalarL2ToL2State1Equiv
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)))).trans
    (eProd.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (StateVec 1) (L2State 0 1 1)).symm)

private lemma coupledWitnessEquiv_apply
    (p : WithLp 2 (ℝ × Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)))) :
    coupledWitnessEquiv p =
      WithLp.toLp 2 (scalarToStateVec1Equiv (WithLp.ofLp p).1,
        scalarL2ToL2State1Equiv (WithLp.ofLp p).2) := rfl

private lemma coupledWitnessEquiv_symm_apply (u : CoupledState 0 1 1 1) :
    coupledWitnessEquiv.symm u =
      WithLp.toLp 2 (scalarToStateVec1Equiv.symm (WithLp.ofLp u).1,
        scalarL2ToL2State1Equiv.symm (WithLp.ofLp u).2) := rfl

/-- Concrete Dirichlet-coupled PDE-ODE system on `[0, 1]` witnessing Theorem 10:
`\dot{x} = -3 x + (1/2) ∫₀¹ z(s) ds`, `z_t = (1/2) x - z + z_{ss}`, `z(0) = z(1) = 0`. -/
noncomputable def dirichletCoupledWitnessSystem : PdeOdeSystem 0 1 1 1 1 1 1 1 where
  A := Matrix.of ![![-3]]
  B := 1
  C := 1
  A0 := fun _ ↦ -1
  A1 := fun _ ↦ 0
  A2 := fun _ ↦ 1
  B1 := fun _ ↦ Matrix.of ![![1 / 2]]
  C1 := 0
  Ca := fun _ ↦ Matrix.of ![![1 / 2]]
  Cb := fun _ ↦ 0
  Bc := dirichletBC1
  L1 := 0
  L2 := 1
  L3 := 1
  L4 := 0
  continuousOn_A0 := continuousOn_const
  continuousOn_A1 := continuousOn_const
  continuousOn_A2 := continuousOn_const
  continuousOn_B1 := continuousOn_const
  continuousOn_Ca := continuousOn_const
  continuousOn_Cb := continuousOn_const

private noncomputable def witnessPerturbPIParams : PIParams 0 1 1 1 where
  P := 0
  Q1 := fun _ ↦ Matrix.of ![![1 / 2]]
  Q2 := fun _ ↦ Matrix.of ![![1 / 2]]
  S := fun _ ↦ -1
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

private noncomputable def witnessPerturbOp :
    CoupledState 0 1 1 1 →L[ℝ] CoupledState 0 1 1 1 :=
  piOp zero_le_one witnessPerturbPIParams

private noncomputable def witnessOdeSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
    ((-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

private noncomputable def witnessPdeSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) :=
  (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup

private lemma witnessPdeSemigroup_def :
    witnessPdeSemigroup =
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup := rfl

private noncomputable def witnessBaseSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState 0 1 1 1) :=
  (witnessOdeSemigroup.prodL2 witnessPdeSemigroup).similar coupledWitnessEquiv

private lemma witnessBaseSemigroup_def :
    witnessBaseSemigroup =
      (witnessOdeSemigroup.prodL2 witnessPdeSemigroup).similar coupledWitnessEquiv := rfl

private lemma pmap_apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T₁ T₂ : E →ₗ.[ℝ] E) (h : T₁ = T₂) (z : E) (h₁ : z ∈ T₁.domain) (h₂ : z ∈ T₂.domain) :
    T₁ ⟨z, h₁⟩ = T₂ ⟨z, h₂⟩ := by
  subst h
  rfl

private lemma exists_witnessSemigroup_spec :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState 0 1 1 1),
      S.generator = (witnessPerturbOp : CoupledState 0 1 1 1 →ₗ[ℝ] CoupledState 0 1 1 1) +ᵥ
        witnessBaseSemigroup.generator := by
  obtain ⟨ω, M, hbound⟩ := witnessBaseSemigroup.existsGrowthBound
  obtain ⟨S, hgen, _⟩ := witnessBaseSemigroup.exists_generator_eq_vadd hbound witnessPerturbOp
  exact ⟨S, hgen⟩

/-- Genuine unbounded strongly continuous semigroup on `ℝ¹ × L₂¹[0, 1]` generated by
`dirichletCoupledWitnessSystem.coupledOpApply`. -/
noncomputable def dirichletCoupledWitnessSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState 0 1 1 1) :=
  Classical.choose exists_witnessSemigroup_spec

private lemma dirichletCoupledWitnessSemigroup_gen_eq :
    dirichletCoupledWitnessSemigroup.generator =
      (witnessPerturbOp : CoupledState 0 1 1 1 →ₗ[ℝ] CoupledState 0 1 1 1) +ᵥ
        witnessBaseSemigroup.generator :=
  Classical.choose_spec exists_witnessSemigroup_spec

private lemma laplacian_domain_to_w22 (z₀ : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)))
    (hz₀ : z₀ ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain) :
    ∃ w : W22Function 0 1 1,
      w.toL2 = scalarL2ToL2State1Equiv z₀ ∧
        dirichletBC1.toEuclideanLin w.boundaryTrace = 0 ∧
        w.zss = scalarL2ToL2State1Equiv (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen
          ⟨z₀, by rw [TauCeti.PDE.dirichletLaplacianL2_domain_def]; exact hz₀⟩) := by
  let Δz : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨z₀, hz₀⟩
  obtain ⟨uW, huW_val, huW_var⟩ :=
    TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain unitIntervalOpen ⟨z₀, hz₀⟩
  have hd₁ : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (TauCeti.W1p.value (uW : TauCeti.W1p volume unitIntervalOpen 2))
      (TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2)) 1 := by
    have hwf := TauCeti.hasWeakFDerivOn_iff.mp
      (TauCeti.W1p.hasWeakFDerivOn (uW : TauCeti.W1p volume unitIntervalOpen 2)) 1
    simpa only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul] using hwf
  have hd₂ : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2)) Δz 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      TauCeti.W1p.locallyIntegrableOn_gradient (uW : TauCeti.W1p volume unitIntervalOpen 2),
      MeasureTheory.Lp.locallyIntegrableOn Δz one_le_two, fun φ ↦ ?_⟩
    let vφ : TauCeti.W1p0 volume unitIntervalOpen 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hvar := huW_var vφ
    have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
        TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2) x =
        ⟪TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2),
          TauCeti.W1p.gradient (vφ : TauCeti.W1p volume unitIntervalOpen 2)⟫_ℝ := by
      have h1 : ∀ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2) x =
          ⟪TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2) x,
            gradient (φ : ℝ → ℝ) x⟫_ℝ := fun x ↦ by
        rw [RCLike.inner_apply, conj_trivial, gradient_eq_deriv', ← TauCeti.lineDeriv_one,
          smul_eq_mul, mul_comm]
      simp_rw [h1]
      rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient
        (TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2)) φ.tsupport_subset,
        MeasureTheory.L2.inner_def]
      refine MeasureTheory.setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet ?_
      have hae : (TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) : ℝ → ℝ) =ᵐ[
            volume.restrict (unitIntervalOpen : Set ℝ)] fun x ↦ gradient (φ : ℝ → ℝ) x := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
      have hae' := (MeasureTheory.ae_restrict_iff' unitIntervalOpen.isOpen.measurableSet).mp hae
      filter_upwards [hae'] with x hx hx_mem
      have hx' := hx hx_mem
      change ⟪TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2) x,
          gradient (φ : ℝ → ℝ) x⟫_ℝ =
        ⟪TauCeti.W1p.gradient (uW : TauCeti.W1p volume unitIntervalOpen 2) x,
          (TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) : ℝ → ℝ) x⟫_ℝ
      rw [hx']
    have hR : -∫ x, (φ : ℝ → ℝ) x • Δz x =
        -⟪Δz, TauCeti.W1p.value (vφ : TauCeti.W1p volume unitIntervalOpen 2)⟫_ℝ := by
      congr 1
      rw [MeasureTheory.L2.inner_def,
        ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ]
      refine MeasureTheory.setIntegral_congr_ae unitIntervalOpen.isOpen.measurableSet ?_
      have hae : (TauCeti.W1p.value
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) : ℝ → ℝ) =ᵐ[
            volume.restrict (unitIntervalOpen : Set ℝ)] (φ : ℝ → ℝ) :=
        TauCeti.W1p.value_ofTestFunctionₗ_ae φ
      have hae' := (MeasureTheory.ae_restrict_iff' unitIntervalOpen.isOpen.measurableSet).mp hae
      filter_upwards [hae'] with x hx hx_mem
      have hx' := hx hx_mem
      change (φ : ℝ → ℝ) x • Δz x =
        ⟪Δz x, (TauCeti.W1p.value
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 φ) : ℝ → ℝ) x⟫_ℝ
      rw [hx', RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    rw [hL, hR, hvar]
  obtain ⟨wSob, hw_val, _, hw_zss⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
      (MeasureTheory.Lp.memLp _) (MeasureTheory.Lp.memLp _) (MeasureTheory.Lp.memLp _) hd₁ hd₂
  let u : W22Vec 0 1 1 := fun _ ↦ wSob
  let w : W22Function 0 1 1 := W22Function.ofWkp zero_lt_one u
  have hlower : TauCeti.Wkp.lowerOrder 1 wSob = (uW : TauCeti.W1p volume unitIntervalOpen 2) := by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_lowerOrder_one]
    exact Lp.ext hw_val
  have htrace : TauCeti.W1p.intervalTraceL zero_lt_one
      (uW : TauCeti.W1p volume unitIntervalOpen 2) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one uW.property
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [Lp.ext_iff]
    have h1 := w.toL2_ae_eq
    have h2 : (scalarL2ToL2State1Equiv z₀ : ℝ → StateVec 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z₀ s) :=
      scalarL2ToL2State1Equiv_ae z₀
    have h3 : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 wSob) (projIcc 0 1 zero_le_one s)) =ᵐ[
          volume.restrict (Icc (0 : ℝ) 1)] z₀ := by
      have hae := ae_of_measure_eq restrict_unitOpen_eq_Icc
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
          (TauCeti.Wkp.lowerOrder 1 wSob))
      rw [hlower]
      rw [hlower, huW_val] at hae
      dsimp only at hae
      exact Filter.EventuallyEq.symm hae
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    rw [hs1, hs2]
    dsimp only [w]
    rw [W22Function.ofWkp_z]
    ext i; fin_cases i
    simp [u, hs3]
  · have htrace_pair := htrace
    rw [TauCeti.W1p.intervalTraceL_apply zero_lt_one
      (uW : TauCeti.W1p volume unitIntervalOpen 2)] at htrace_pair
    have hwz0 : w.z 0 = 0 := by
      ext i; fin_cases i
      dsimp only [w]
      rw [W22Function.ofWkp_z, WithLp.ofLp_toLp]
      dsimp only [u]
      rw [hlower, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
      exact congrArg Prod.fst htrace_pair
    have hwz1 : w.z 1 = 0 := by
      ext i; fin_cases i
      dsimp only [w]
      rw [W22Function.ofWkp_z, WithLp.ofLp_toLp]
      dsimp only [u]
      rw [hlower, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)]
      exact congrArg Prod.snd htrace_pair
    ext i
    fin_cases i <;>
      simp [W22Function.boundaryTrace_apply, hwz0, hwz1, dirichletBC1_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [W22Function.ofWkp_zss, Lp.ext_iff]
    have h1 : (W22Vec.zss u : ℝ → StateVec 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ TauCeti.Wkp.iteratedGradient 1 wSob s 1) :=
      ae_of_measure_eq restrict_unitOpen_eq_Icc (W22Vec.zss_ae_eq_iteratedGradient u)
    have h2 : (scalarL2ToL2State1Equiv Δz : ℝ → StateVec 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Δz s) :=
      scalarL2ToL2State1Equiv_ae Δz
    have h3 : (fun s ↦ TauCeti.Wkp.iteratedGradient 1 wSob s 1) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] Δz :=
      ae_of_measure_eq restrict_unitOpen_eq_Icc hw_zss
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    rw [hs1, hs2, hs3]

/-- Domain regularity and exact generator coincidence of `dirichletCoupledWitnessSemigroup` with
`dirichletCoupledWitnessSystem.coupledOpApply`. -/
theorem dirichletCoupledWitnessSemigroup_generator
    (u : dirichletCoupledWitnessSemigroup.domain) :
    ∃ (x : StateVec 1) (w : W22Function 0 1 1),
      (u : CoupledState 0 1 1 1) = WithLp.toLp 2 (x, w.toL2) ∧
        dirichletBC1.toEuclideanLin w.boundaryTrace = 0 ∧
        dirichletCoupledWitnessSemigroup.generator
            ⟨(u : CoupledState 0 1 1 1), by
              rw [dirichletCoupledWitnessSemigroup.generator_domain]; exact u.property⟩ =
          dirichletCoupledWitnessSystem.coupledOpApply x w := by
  have hu_base : (u : CoupledState 0 1 1 1) ∈ witnessBaseSemigroup.domain := by
    have hdom : dirichletCoupledWitnessSemigroup.domain = witnessBaseSemigroup.domain := by
      rw [← dirichletCoupledWitnessSemigroup.generator_domain,
        ← witnessBaseSemigroup.generator_domain, dirichletCoupledWitnessSemigroup_gen_eq]
      rfl
    exact hdom ▸ u.property
  have hu_sim : (u : CoupledState 0 1 1 1) ∈
      ((witnessOdeSemigroup.prodL2 witnessPdeSemigroup).similar coupledWitnessEquiv).domain := by
    rwa [← witnessBaseSemigroup_def]
  have hu_prod : coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1) ∈
      (witnessOdeSemigroup.prodL2 witnessPdeSemigroup).domain :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff _
      coupledWitnessEquiv _).mp hu_sim
  have hmem := (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_prodL2_domain_iff _ _ _).mp
    hu_prod
  have hz₀ : (WithLp.ofLp (coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1))).2 ∈
      (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain := by
    have h := hmem.2
    rw [witnessPdeSemigroup_def, ← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      TauCeti.PDE.dirichletSemigroupL2_generator_eq] at h
    exact h
  obtain ⟨w, hw_l2, hbc, hw_zss⟩ := laplacian_domain_to_w22 _ hz₀
  let x : StateVec 1 := (WithLp.ofLp (u : CoupledState 0 1 1 1)).1
  have hu_eq : (u : CoupledState 0 1 1 1) = WithLp.toLp 2 (x, w.toL2) := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    rw [hw_l2]
    dsimp only [coupledWitnessEquiv_symm_apply, WithLp.ofLp_toLp]
    exact (scalarL2ToL2State1Equiv.apply_symm_apply (WithLp.ofLp (u : CoupledState 0 1 1 1)).2).symm
  refine ⟨x, w, hu_eq, hbc, ?_⟩
  have hgen_vadd :
      dirichletCoupledWitnessSemigroup.generator
          ⟨(u : CoupledState 0 1 1 1), by
            rw [dirichletCoupledWitnessSemigroup.generator_domain]; exact u.property⟩ =
        witnessPerturbOp (u : CoupledState 0 1 1 1) +
          witnessBaseSemigroup.generator
            ⟨(u : CoupledState 0 1 1 1), by
              rw [witnessBaseSemigroup.generator_domain]; exact hu_base⟩ := by
    rw [pmap_apply_eq_of_eq _ _ dirichletCoupledWitnessSemigroup_gen_eq _ _ (by
        rw [LinearPMap.vadd_domain, witnessBaseSemigroup.generator_domain]
        exact hu_base), LinearPMap.vadd_apply]
    rfl
  rw [hgen_vadd]
  have hbase : witnessBaseSemigroup.generator
      ⟨(u : CoupledState 0 1 1 1), by
        rw [witnessBaseSemigroup.generator_domain]; exact hu_base⟩ =
      WithLp.toLp 2 ((-3 : ℝ) • x, w.zss) := by
    rw [pmap_apply_eq_of_eq witnessBaseSemigroup.generator
        ((witnessOdeSemigroup.prodL2 witnessPdeSemigroup).similar coupledWitnessEquiv).generator
        (congrArg TauCeti.Semigroups.StronglyContinuousSemigroup.generator
          witnessBaseSemigroup_def)
        (u : CoupledState 0 1 1 1) _ (by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hu_sim),
      TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply _
        coupledWitnessEquiv hu_sim,
      TauCeti.Semigroups.StronglyContinuousSemigroup.prodL2_generator_apply]
    dsimp only
    have hode_act : ∀ h : (coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1)).fst ∈
        witnessOdeSemigroup.generator.domain,
        witnessOdeSemigroup.generator
          ⟨(coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1)).fst, h⟩ =
          (-3 : ℝ) * scalarToStateVec1Equiv.symm x := fun h ↦ by
      rw [pmap_apply_eq_of_eq witnessOdeSemigroup.generator _
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator _) _ _
        Submodule.mem_top]
      change (-3 : ℝ) * (WithLp.ofLp (coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1))).1 = _
      rw [coupledWitnessEquiv_symm_apply]
    have hpde_act : ∀ h : (coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1)).snd ∈
        witnessPdeSemigroup.generator.domain,
        witnessPdeSemigroup.generator
          ⟨(coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1)).snd, h⟩ =
          TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen
            ⟨(WithLp.ofLp (coupledWitnessEquiv.symm (u : CoupledState 0 1 1 1))).2, by
              rw [TauCeti.PDE.dirichletLaplacianL2_domain_def]; exact hz₀⟩ := fun h ↦
      pmap_apply_eq_of_eq witnessPdeSemigroup.generator
        (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen)
        (TauCeti.PDE.dirichletSemigroupL2_generator_eq unitIntervalOpen) _ _ _
    rw [hode_act _, hpde_act _, coupledWitnessEquiv_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · ext i; fin_cases i
      simp [scalarToStateVec1Equiv_apply, scalarToStateVec1Equiv_symm_apply]
    · exact hw_zss.symm
  rw [hbase, hu_eq]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · have hpert_fst : (WithLp.ofLp (witnessPerturbOp (WithLp.toLp 2 (x, w.toL2)))).1 =
        (WithLp.ofLp (WithLp.toLp 2 ((0 : StateVec 1), (0 : L2State 0 1 1)))).1 +
          ∫ s in (0 : ℝ)..1, (Matrix.of ![![1 / 2]] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (w.toL2 s) := by
      rw [witnessPerturbOp, piOp_apply_fst, piEvalFst_def]
      simp [witnessPerturbPIParams]
    have hsys_fst : (WithLp.ofLp (dirichletCoupledWitnessSystem.coupledOpApply x w)).1 =
        (-3 : ℝ) • x +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (dirichletCoupledWitnessSystem.pdeOutput w) := by
      rw [PdeOdeSystem.coupledOpApply_fst]
      have hA : dirichletCoupledWitnessSystem.A = Matrix.of ![![-3]] := rfl
      have hB : dirichletCoupledWitnessSystem.B = 1 := rfl
      have hL1 : dirichletCoupledWitnessSystem.L1 = 0 := rfl
      have hL2 : dirichletCoupledWitnessSystem.L2 = 1 := rfl
      rw [hA, hB, hL1, hL2, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
      ext i; fin_cases i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
    rw [WithLp.ofLp_add, Prod.fst_add, hpert_fst, hsys_fst]
    simp only [zero_add, PdeOdeSystem.pdeOutput_def, witness_toEuclideanLin_one]
    have hC1 : dirichletCoupledWitnessSystem.C1 = 0 := rfl
    have hCa : dirichletCoupledWitnessSystem.Ca = fun _ ↦ Matrix.of ![![1 / 2]] := rfl
    have hCb : dirichletCoupledWitnessSystem.Cb = fun _ ↦ 0 := rfl
    rw [hC1, witness_toEuclideanLin_zero, zero_add, add_comm _ ((-3 : ℝ) • x)]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hae : (fun s ↦ (Matrix.of ![![1 / 2]] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
        (w.toL2 s)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun s ↦
          ((dirichletCoupledWitnessSystem.Ca s).toEuclideanLin (w.z s) +
            (dirichletCoupledWitnessSystem.Cb s).toEuclideanLin (w.zs s)) := by
      have hw := w.toL2_ae_eq
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hw
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hw] with s hs hs_ioc
      rw [hs (Ioc_subset_Icc_self hs_ioc), hCa, hCb, witness_toEuclideanLin_zero, add_zero]
    exact MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mp hae)
  · rw [Lp.ext_iff]
    have hp_ae : (WithLp.ofLp (witnessPerturbOp (WithLp.toLp 2 (x, w.toL2)))).2 =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] fun s ↦
          piEvalSnd 0 1 witnessPerturbPIParams x (w.toL2 : ℝ → StateVec 1) s :=
      piOp_apply_snd_ae zero_le_one witnessPerturbPIParams (WithLp.toLp 2 (x, w.toL2))
    have hs_ae := dirichletCoupledWitnessSystem.coupledOpApply_snd_ae x w
    have hw_ae := w.toL2_ae_eq
    rw [WithLp.ofLp_add, Prod.snd_add]
    filter_upwards [hp_ae, hs_ae, hw_ae, Lp.coeFn_add
      (WithLp.ofLp (witnessPerturbOp (WithLp.toLp 2 (x, w.toL2)))).2 w.zss] with s hp hs hw hadd
    rw [hadd, Pi.add_apply, hp, hs, piEvalSnd_def]
    have hB1 : dirichletCoupledWitnessSystem.B1 = fun _ ↦ Matrix.of ![![1 / 2]] := rfl
    have hL3 : dirichletCoupledWitnessSystem.L3 = 1 := rfl
    have hL4 : dirichletCoupledWitnessSystem.L4 = 0 := rfl
    have hC : dirichletCoupledWitnessSystem.C = 1 := rfl
    have hA0 : dirichletCoupledWitnessSystem.A0 = fun _ ↦ -1 := rfl
    have hA1 : dirichletCoupledWitnessSystem.A1 = fun _ ↦ 0 := rfl
    have hA2 : dirichletCoupledWitnessSystem.A2 = fun _ ↦ 1 := rfl
    rw [hB1, hL3, hL4, hC, hA0, hA1, hA2, hw]
    simp [witnessPerturbPIParams, intervalIntegral.integral_zero]

private lemma witness_fundamentalG1 (s η : ℝ) :
    fundamentalG1 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![η * (s - 1)]] := by
  have hinv : Ring.inverse (dirichletBC1 * boundaryBd 0 1 1) = Matrix.of ![![1, 0], ![-1, 1]] := by
    let invM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
    have hmul : invM * (dirichletBC1 * boundaryBd 0 1 1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invM, dirichletBC1_apply, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_four]
    have h := congrArg (fun M ↦ M * Ring.inverse (dirichletBC1 * boundaryBd 0 1 1)) hmul
    simpa [Matrix.mul_assoc, Ring.mul_inverse_cancel _ dirichletBC1_isUnit_BcBd] using h.symm
  rw [fundamentalG1_def, fundamentalBa_def, fundamentalBf_def, hinv]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelA_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

private lemma witness_fundamentalG2 (s η : ℝ) :
    fundamentalG2 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![s * (η - 1)]] := by
  have hinv : Ring.inverse (dirichletBC1 * boundaryBd 0 1 1) = Matrix.of ![![1, 0], ![-1, 1]] := by
    let invM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
    have hmul : invM * (dirichletBC1 * boundaryBd 0 1 1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invM, dirichletBC1_apply, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_four]
    have h := congrArg (fun M ↦ M * Ring.inverse (dirichletBC1 * boundaryBd 0 1 1)) hmul
    simpa [Matrix.mul_assoc, Ring.mul_inverse_cancel _ dirichletBC1_isUnit_BcBd] using h.symm
  rw [fundamentalG2_def, fundamentalBa_def, fundamentalBf_def, hinv]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelA_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

private noncomputable def witnessGexp : PIParams 0 1 1 1 where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 0
  R1 := fun s η ↦ Matrix.of fun _ _ ↦ η * (s - 1)
  R2 := fun s η ↦ Matrix.of fun _ _ ↦ s * (η - 1)
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private lemma witness_fundamentalState_eq :
    piOp zero_le_one (fundamentalStatePIParams 0 1 1 1 dirichletBC1) =
      piOp zero_le_one witnessGexp := by
  refine piOp_eq_of_eqOn zero_le_one (by simp [witnessGexp])
    (fun _ _ ↦ by simp [witnessGexp]) (fun _ _ ↦ by simp [witnessGexp])
    (fun _ _ ↦ by simp [witnessGexp]) (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · ext i j; fin_cases i; fin_cases j
    simpa [witnessGexp] using congrFun (congrFun (witness_fundamentalG1 s η) 0) 0
  · ext i j; fin_cases i; fin_cases j
    simpa [witnessGexp] using congrFun (congrFun (witness_fundamentalG2 s η) 0) 0

private noncomputable def witnessUexp : PIParams 0 1 1 1 where
  P := Matrix.of ![![-3]]
  Q1 := fun s ↦ Matrix.of fun _ _ ↦ s ^ 2 / 4 - s / 4
  Q2 := fun _ ↦ Matrix.of ![![1 / 2]]
  S := fun _ ↦ 1
  R1 := fun s η ↦ Matrix.of fun _ _ ↦ -(η * s) + η
  R2 := fun s η ↦ Matrix.of fun _ _ ↦ -(η * s) + s
  continuousOn_Q1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private lemma witness_coupledPIParams_eq :
    piOp zero_le_one dirichletCoupledWitnessSystem.coupledPIParams =
      piOp zero_le_one witnessUexp := by
  have hA : dirichletCoupledWitnessSystem.A = Matrix.of ![![-3]] := rfl
  have hB : dirichletCoupledWitnessSystem.B = 1 := rfl
  have hC : dirichletCoupledWitnessSystem.C = 1 := rfl
  have hA0 : dirichletCoupledWitnessSystem.A0 = fun _ ↦ -1 := rfl
  have hA1 : dirichletCoupledWitnessSystem.A1 = fun _ ↦ 0 := rfl
  have hA2 : dirichletCoupledWitnessSystem.A2 = fun _ ↦ 1 := rfl
  have hB1 : dirichletCoupledWitnessSystem.B1 = fun _ ↦ Matrix.of ![![1 / 2]] := rfl
  have hC1 : dirichletCoupledWitnessSystem.C1 = 0 := rfl
  have hCa : dirichletCoupledWitnessSystem.Ca = fun _ ↦ Matrix.of ![![1 / 2]] := rfl
  have hCb : dirichletCoupledWitnessSystem.Cb = fun _ ↦ 0 := rfl
  have hL1 : dirichletCoupledWitnessSystem.L1 = 0 := rfl
  have hL2 : dirichletCoupledWitnessSystem.L2 = 1 := rfl
  have hL3 : dirichletCoupledWitnessSystem.L3 = 1 := rfl
  have hL4 : dirichletCoupledWitnessSystem.L4 = 0 := rfl
  have hBc : dirichletCoupledWitnessSystem.Bc = dirichletBC1 := rfl
  have hker : ∀ s : ℝ, dirichletCoupledWitnessSystem.boundaryOutputKernel s = 0 := fun s ↦ by
    rw [PdeOdeSystem.boundaryOutputKernel_def, hC1]
    simp
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · simp [hA, hB, hL1, hC, witnessUexp]
  · ext i j; fin_cases i; fin_cases j
    simp only [PdeOdeSystem.coupledPIParams_Q1, hB, hL2, hCa, hCb, hker, hBc,
      witness_fundamentalG1, witness_fundamentalG2, witnessUexp, Matrix.one_mul, Matrix.mul_zero,
      zero_mul, matrixIntervalIntegral_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, sub_eq_add_neg, intervalIntegral.integral_add,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    simp only [witness_integral_const_mul_id, integral_id]
    ring
  · simp [hB1, hL3, hC, witnessUexp]
  · simp [hA2, witnessUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [hA0, hA1, hB1, hL4, hCa, hCb, hker, hBc, witness_fundamentalG1, witnessUexp]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp [hA0, hA1, hB1, hL4, hCa, hCb, hker, hBc, witness_fundamentalG2, witnessUexp]
    ring

private def witnessZ1 (_s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

private def witnessZ2 (s η : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i.val = 0 then η
    else if i.val = 1 then η - 1
    else if i.val = 2 then (s - 1) * η
    else s * (η - 1)

private lemma continuousOn_witnessZ2 :
    ContinuousOn (Function.uncurry witnessZ2) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun _ ↦ ?_
  fin_cases i
  · simp only [Function.uncurry, witnessZ2, Matrix.of_apply, ↓reduceIte]
    fun_prop
  · simp only [Function.uncurry, witnessZ2, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    fun_prop
  · simp only [Function.uncurry, witnessZ2, Matrix.of_apply, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte]
    fun_prop
  · simp only [Function.uncurry, witnessZ2, Matrix.of_apply, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte]
    fun_prop

private lemma witness_isPolynomialBasis (T : Matrix (GramIdx 1 1 4) (GramIdx 1 1 4) ℝ) :
    IsPolynomialBasis 0 2
      ({ T := T
         Z1 := witnessZ1
         Z2 := witnessZ2
         continuousOn_Z1 := continuousOn_const
         continuousOn_Z2 := continuousOn_witnessZ2 } : PositivityGramData 0 1 1 1 1 4) := by
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hX0 : X0.totalDegree ≤ 1 := by simp [X0, MvPolynomial.totalDegree_X]
  have hX1 : X1.totalDegree ≤ 1 := by simp [X1, MvPolynomial.totalDegree_X]
  refine (isPolynomialBasis_iff 0 2 _).mpr ⟨⟨Matrix.of fun _ _ ↦ (1 : Polynomial ℝ),
    fun i j ↦ by simp, ?_⟩,
    ⟨Matrix.of fun i _ ↦
      if i.val = 0 then X1
      else if i.val = 1 then X1 - 1
      else if i.val = 2 then (X0 - 1) * X1
      else X0 * (X1 - 1), fun i j ↦ ?_, ?_⟩⟩
  · funext s; ext i j; fin_cases i; fin_cases j; simp [witnessZ1]
  · fin_cases i <;> fin_cases j
    · simp only [Matrix.of_apply, ↓reduceIte]; omega
    · simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte]
      have hd : (X1 - 1).totalDegree ≤
          max X1.totalDegree (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
        rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
        exact MvPolynomial.totalDegree_add _ _
      rw [MvPolynomial.totalDegree_C] at hd
      omega
    · simp only [Matrix.of_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      have hd1 : (X0 - 1).totalDegree ≤ 1 := by
        have hd : (X0 - 1).totalDegree ≤
            max X0.totalDegree (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
          rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
          exact MvPolynomial.totalDegree_add _ _
        rw [MvPolynomial.totalDegree_C] at hd
        omega
      have hd2 := MvPolynomial.totalDegree_mul (X0 - 1) X1
      omega
    · simp only [Matrix.of_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      have hd1 : (X1 - 1).totalDegree ≤ 1 := by
        have hd : (X1 - 1).totalDegree ≤
            max X1.totalDegree (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
          rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
          exact MvPolynomial.totalDegree_add _ _
        rw [MvPolynomial.totalDegree_C] at hd
        omega
      have hd2 := MvPolynomial.totalDegree_mul X0 (X1 - 1)
      omega
  · funext s η; ext i j; fin_cases i <;> fin_cases j <;> simp [witnessZ2, X0, X1]

private noncomputable def witnessGramPosT : Matrix (GramIdx 1 1 4) (GramIdx 1 1 4) ℝ :=
  Matrix.of fun i j ↦
    if i = gramBlk1 0 ∧ j = gramBlk1 0 then 1 / 2
    else if i = gramBlk2 0 ∧ j = gramBlk2 0 then 1 / 2
    else 0

private noncomputable def witnessGramPosData : PositivityGramData 0 1 1 1 1 4 where
  T := witnessGramPosT
  Z1 := witnessZ1
  Z2 := witnessZ2
  continuousOn_Z1 := continuousOn_const
  continuousOn_Z2 := continuousOn_witnessZ2

private lemma witnessGramPosData_T : witnessGramPosData.T = witnessGramPosT := rfl
private lemma witnessGramPosData_Z1 : witnessGramPosData.Z1 = witnessZ1 := rfl
private lemma witnessGramPosData_Z2 : witnessGramPosData.Z2 = witnessZ2 := rfl

private lemma witnessGramPosT_posSemidef : witnessGramPosT.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, witnessGramPosT, Matrix.of_apply]
    aesop
  · have hquad : star x ⬝ᵥ witnessGramPosT *ᵥ x =
        (1 / 2 : ℝ) * x (gramBlk1 0) ^ 2 + (1 / 2 : ℝ) * x (gramBlk2 0) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_four, witnessGramPosT, Matrix.of_apply,
        gramBlk1_def, gramBlk2_def]
      norm_num
      ring
    rw [hquad]
    positivity

/-- Lower coercivity certificate `identityPIParams 0 1 1 1 - (1/2) I ∈ \Phi_{0, 2}`. -/
theorem witness_pos_cone :
    InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 2
      (identityPIParams 0 1 1 1 - (1 / 2 : ℝ) • identityPIParams 0 1 1 1) := by
  refine (inPositiveCone_def zero_le_one 0 2 _).mpr
    ⟨1, 4, witnessGramPosData, witnessGramPosT_posSemidef, witness_isPolynomialBasis _, ?_⟩
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosT]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosData_Z1, witnessGramPosData_Z2,
      witnessGramPosT, matrixIntervalIntegral_apply, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosData_Z1, witnessGramPosData_Z2,
      witnessGramPosT, matrixIntervalIntegral_apply, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosData_Z1, witnessGramPosT, witnessZ1]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosData_Z1, witnessGramPosData_Z2,
      witnessGramPosT, witnessZ2, matrixIntervalIntegral_apply, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramPosData_T, witnessGramPosData_Z1, witnessGramPosData_Z2,
      witnessGramPosT, witnessZ2, matrixIntervalIntegral_apply, Matrix.mul_apply]

private noncomputable def witnessGramDerivT : Matrix (GramIdx 1 1 4) (GramIdx 1 1 4) ℝ :=
  Matrix.of fun i j ↦
    if i = gramBlk1 0 ∧ j = gramBlk1 0 then 11 / 2
    else if (i = gramBlk1 0 ∧ (j = gramBlk3 2 ∨ j = gramBlk4 3)) ∨
        ((i = gramBlk3 2 ∨ i = gramBlk4 3) ∧ j = gramBlk1 0) then -1
    else if (i = gramBlk3 2 ∨ i = gramBlk4 3) ∧ (j = gramBlk3 2 ∨ j = gramBlk4 3) then 3 / 2
    else if (i = gramBlk3 0 ∨ i = gramBlk4 1) ∧ (j = gramBlk3 0 ∨ j = gramBlk4 1) then 2
    else 0

private noncomputable def witnessGramDerivData : PositivityGramData 0 1 1 1 1 4 where
  T := witnessGramDerivT
  Z1 := witnessZ1
  Z2 := witnessZ2
  continuousOn_Z1 := continuousOn_const
  continuousOn_Z2 := continuousOn_witnessZ2

private lemma witnessGramDerivData_T : witnessGramDerivData.T = witnessGramDerivT := rfl
private lemma witnessGramDerivData_Z1 : witnessGramDerivData.Z1 = witnessZ1 := rfl
private lemma witnessGramDerivData_Z2 : witnessGramDerivData.Z2 = witnessZ2 := rfl

private lemma witnessGramDerivT_posSemidef : witnessGramDerivT.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, witnessGramDerivT, Matrix.of_apply]
    aesop
  · have hquad : star x ⬝ᵥ witnessGramDerivT *ᵥ x =
        (29 / 6 : ℝ) * x (gramBlk1 0) ^ 2 +
          (3 / 2 : ℝ) * (x (gramBlk3 2) + x (gramBlk4 3) - (2 / 3 : ℝ) * x (gramBlk1 0)) ^ 2 +
          (2 : ℝ) * (x (gramBlk3 0) + x (gramBlk4 1)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_four, witnessGramDerivT, Matrix.of_apply,
        gramBlk1_def, gramBlk3_def, gramBlk4_def]
      norm_num
      ring
    rw [hquad]
    positivity

private lemma witnessDeriv_blk12 : witnessGramDerivData.block gramBlk1 gramBlk2 = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_blk22 : witnessGramDerivData.block gramBlk2 gramBlk2 = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_blk23 : witnessGramDerivData.block gramBlk2 gramBlk3 = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_blk42 : witnessGramDerivData.block gramBlk4 gramBlk2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_blk32 : witnessGramDerivData.block gramBlk3 gramBlk2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_blk24 : witnessGramDerivData.block gramBlk2 gramBlk4 = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [witnessGramDerivData_T, witnessGramDerivT]

private lemma witnessDeriv_quad13 (η s : ℝ) :
    (witnessGramDerivData.block gramBlk1 gramBlk3 * witnessZ2 η s) 0 0 = s - s * η := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witnessDeriv_quad14 (η s : ℝ) :
    (witnessGramDerivData.block gramBlk1 gramBlk4 * witnessZ2 η s) 0 0 = (1 - s) * η := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witnessDeriv_quad33 (θ s η : ℝ) :
    ((witnessZ2 θ s).transpose * witnessGramDerivData.block gramBlk3 gramBlk3 *
        witnessZ2 θ η) 0 0 =
      (7 / 2 : ℝ) * s * η - 3 * s * η * θ + (3 / 2 : ℝ) * s * η * θ ^ 2 := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witnessDeriv_quad43 (θ s η : ℝ) :
    ((witnessZ2 θ s).transpose * witnessGramDerivData.block gramBlk4 gramBlk3 *
        witnessZ2 θ η) 0 0 =
      2 * (s - 1) * η - (3 / 2 : ℝ) * (s - 1) * η * θ +
        (3 / 2 : ℝ) * (s - 1) * η * θ ^ 2 := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witnessDeriv_quad34 (θ s η : ℝ) :
    ((witnessZ2 θ s).transpose * witnessGramDerivData.block gramBlk3 gramBlk4 *
        witnessZ2 θ η) 0 0 =
      2 * s * (η - 1) - (3 / 2 : ℝ) * s * (η - 1) * θ +
        (3 / 2 : ℝ) * s * (η - 1) * θ ^ 2 := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witnessDeriv_quad44 (θ s η : ℝ) :
    ((witnessZ2 θ s).transpose * witnessGramDerivData.block gramBlk4 gramBlk4 *
        witnessZ2 θ η) 0 0 =
      2 * (s - 1) * (η - 1) + (3 / 2 : ℝ) * (s - 1) * (η - 1) * θ ^ 2 := by
  conv_lhs =>
    simp [witnessGramDerivData_T, witnessGramDerivT, witnessZ2, Matrix.mul_apply,
      Fin.sum_univ_four]
  ring

private lemma witness_lmi_LHS_eval (s η : ℝ) :
    let K := identityPIParams 0 1 1 1
    let asymExp := piCompose 0 1 (piCompose 0 1 (piAdjoint witnessGexp) K) witnessUexp
    let gramExp := piCompose 0 1 (piAdjoint witnessGexp) witnessGexp
    let lhs := -(asymExp + piAdjoint asymExp) - (1 / 2 : ℝ) • gramExp
    lhs.P = Matrix.of ![![11 / 2]] ∧
      lhs.Q1 s = Matrix.of ![![s * (1 - s) / 2]] ∧
      lhs.Q2 s = Matrix.of ![![s * (1 - s) / 2]] ∧
      lhs.S s = 0 ∧
      lhs.R1 s η = Matrix.of
        ![![η * (η ^ 2 * s - η ^ 2 + s ^ 3 - 3 * s ^ 2 - 6 * s + 8) / 4]] ∧
      lhs.R2 s η = Matrix.of
        ![![s * (η ^ 3 - 3 * η ^ 2 + η * s ^ 2 - 6 * η - s ^ 2 + 8) / 4]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_P, PIParams.neg_P, PIParams.add_P, PIParams.smul_P,
      piCompose_P, piCompose_Q1, piAdjoint_P, piAdjoint_Q1, identityPIParams_Q1,
      identityPIParams_Q2, identityPIParams_R1, identityPIParams_R2, identityPIParams_P,
      identityPIParams_S, witnessGexp, witnessUexp, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply,
      Matrix.one_apply_eq, zero_mul, mul_zero, mul_one, one_mul, add_zero, zero_add,
      matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_Q1, PIParams.neg_Q1, PIParams.add_Q1, PIParams.smul_Q1,
      piCompose_Q1, piCompose_Q2, piCompose_R1, piCompose_R2, piCompose_S,
      piAdjoint_Q1, piAdjoint_Q2, piAdjoint_R1, piAdjoint_R2, piAdjoint_S,
      piAdjoint_P, piCompose_P, identityPIParams_P, identityPIParams_Q1,
      identityPIParams_Q2, identityPIParams_S, identityPIParams_R1, identityPIParams_R2,
      witnessGexp, witnessUexp, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.zero_apply, Matrix.one_apply_eq, zero_mul, mul_zero, mul_one, one_mul,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, sub_eq_add_neg, pow_two, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, witness_integral_const_mul_id, integral_id]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_Q2, PIParams.neg_Q2, PIParams.add_Q2, PIParams.smul_Q2,
      piCompose_Q1, piCompose_Q2, piCompose_R1, piCompose_R2, piCompose_S,
      piAdjoint_Q1, piAdjoint_Q2, piAdjoint_R1, piAdjoint_R2, piAdjoint_S,
      piAdjoint_P, piCompose_P, identityPIParams_P, identityPIParams_Q1,
      identityPIParams_Q2, identityPIParams_S, identityPIParams_R1, identityPIParams_R2,
      witnessGexp, witnessUexp, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.zero_apply, Matrix.one_apply_eq, zero_mul, mul_zero, mul_one, one_mul,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, sub_eq_add_neg, pow_two, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, witness_integral_const_mul_id, integral_id]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGexp, witnessUexp]
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R1, PIParams.neg_R1, PIParams.add_R1, PIParams.smul_R1,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S,
      piAdjoint_R1, piAdjoint_R2, piAdjoint_Q2, piAdjoint_S,
      identityPIParams_P, identityPIParams_Q1, identityPIParams_Q2, identityPIParams_S,
      identityPIParams_R1, identityPIParams_R2, witnessGexp, witnessUexp,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply, zero_mul, mul_zero, mul_one,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [witness_integral_const_mul_id, witness_integral_xa_bx,
      witness_integral_xa_xb, witness_integral_ax_bx, witness_integral_xax,
      witness_integral_axx, integral_id]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R2, PIParams.neg_R2, PIParams.add_R2, PIParams.smul_R2,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S,
      piAdjoint_R1, piAdjoint_R2, piAdjoint_Q2, piAdjoint_S,
      identityPIParams_P, identityPIParams_Q1, identityPIParams_Q2, identityPIParams_S,
      identityPIParams_R1, identityPIParams_R2, witnessGexp, witnessUexp,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply, zero_mul, mul_zero, mul_one,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [witness_integral_const_mul_id, witness_integral_xa_bx,
      witness_integral_xa_xb, witness_integral_ax_bx, witness_integral_ax_xb,
      witness_integral_xax, witness_integral_axx, integral_id]
    ring

private lemma witness_lmi_RHS_eval (s η : ℝ) :
    let rhs := piOfGramData 0 1 witnessGramDerivData
    rhs.P = Matrix.of ![![11 / 2]] ∧
      rhs.Q1 s = Matrix.of ![![s * (1 - s) / 2]] ∧
      rhs.Q2 s = Matrix.of ![![s * (1 - s) / 2]] ∧
      rhs.S s = 0 ∧
      rhs.R1 s η = Matrix.of
        ![![η * (η ^ 2 * s - η ^ 2 + s ^ 3 - 3 * s ^ 2 - 6 * s + 8) / 4]] ∧
      rhs.R2 s η = Matrix.of
        ![![s * (η ^ 3 - 3 * η ^ 2 + η * s ^ 2 - 6 * η - s ^ 2 + 8) / 4]] := by
  have hQ1 : (piOfGramData 0 1 witnessGramDerivData).Q1 s = Matrix.of ![![s * (1 - s) / 2]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_Q1, witnessGramDerivData_Z2, witnessDeriv_blk12, Matrix.zero_mul,
      zero_add, Matrix.add_apply, matrixIntervalIntegral_apply, Fin.zero_eta,
      witnessDeriv_quad13, witnessDeriv_quad14, Matrix.of_apply, Matrix.cons_val_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [sub_eq_add_neg, intervalIntegral.integral_add, intervalIntegral.integral_neg,
        witness_integral_const_mul_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨?_, hQ1, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [witnessGramDerivData_T, witnessGramDerivT]
  · rw [piOfGramData_Q2, hQ1]
    ext i j; fin_cases i; fin_cases j
    simp
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_S, witnessDeriv_blk22, Matrix.zero_mul, Matrix.mul_zero]
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R1, witnessGramDerivData_Z2, witnessDeriv_blk23, witnessDeriv_blk42,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_apply,
      matrixIntervalIntegral_apply, Fin.zero_eta, witnessDeriv_quad33, witnessDeriv_quad43,
      witnessDeriv_quad44, Matrix.of_apply, Matrix.cons_val_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [sub_eq_add_neg, intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    simp only [witness_integral_const_mul_id, integral_pow]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R2, witnessGramDerivData_Z2, witnessDeriv_blk32, witnessDeriv_blk24,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_apply,
      matrixIntervalIntegral_apply, Fin.zero_eta, witnessDeriv_quad33, witnessDeriv_quad34,
      witnessDeriv_quad44, Matrix.of_apply, Matrix.cons_val_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [sub_eq_add_neg, intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    simp only [witness_integral_const_mul_id, integral_pow]
    ring

/-- Derivative LMI certificate
`lmiDerivPIParams dirichletCoupledWitnessSystem (identityPIParams 0 1 1 1) (1 / 2)`
lies in `\Phi_{0, 2}`. -/
theorem witness_deriv_cone :
    InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 2
      (lmiDerivPIParams dirichletCoupledWitnessSystem (identityPIParams 0 1 1 1) (1 / 2)) := by
  refine (inPositiveCone_def zero_le_one 0 2 _).mpr
    ⟨1, 4, witnessGramDerivData, witnessGramDerivT_posSemidef, witness_isPolynomialBasis _, ?_⟩
  rw [piOp_lmiDerivPIParams_eq_of_eq zero_le_one dirichletCoupledWitnessSystem
    (identityPIParams 0 1 1 1) (1 / 2) witness_fundamentalState_eq witness_coupledPIParams_eq]
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · exact (witness_lmi_LHS_eval 0 0).1.trans (witness_lmi_RHS_eval 0 0).1.symm
  · exact (witness_lmi_LHS_eval s 0).2.1.trans (witness_lmi_RHS_eval s 0).2.1.symm
  · exact (witness_lmi_LHS_eval s 0).2.2.1.trans (witness_lmi_RHS_eval s 0).2.2.1.symm
  · exact (witness_lmi_LHS_eval s 0).2.2.2.1.trans (witness_lmi_RHS_eval s 0).2.2.2.1.symm
  · exact (witness_lmi_LHS_eval s η).2.2.2.2.1.trans (witness_lmi_RHS_eval s η).2.2.2.2.1.symm
  · exact (witness_lmi_LHS_eval s η).2.2.2.2.2.trans (witness_lmi_RHS_eval s η).2.2.2.2.2.symm

/-- Unconditional Theorem 10 exponential stability of the concrete unbounded Dirichlet-coupled
PDE-ODE semigroup `dirichletCoupledWitnessSemigroup`. -/
theorem dirichletCoupledWitnessSemigroup_stable :
    dirichletCoupledWitnessSemigroup.IsUniformlyExponentiallyStable :=
  exponential_stability_of_lmi zero_le_one dirichletCoupledWitnessSystem
    dirichletBC1_isUnit_BcBd dirichletCoupledWitnessSemigroup
    dirichletCoupledWitnessSemigroup_generator (by norm_num : (0 : ℝ) < 1 / 2) 0 2
    (identityPIParams 0 1 1 1) witness_pos_cone witness_deriv_cone

end

end Papers.arxiv_1812_07186
