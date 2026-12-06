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

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_1812_07186.FundamentalIdentities
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical `TauCeti.Wkp` Sobolev Bridge (`W^{2,2}[a, b]`)

Bridges the canonical vector-valued 1D Sobolev space
`W22Vec a b nₚ := Fin nₚ → TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2` (from `TauCeti.Wkp`
and `PaperLib.Analysis.Sobolev.OneDimensionalHigher`) to the representative bundle
`W22Function a b nₚ`, proving compatibility of `L₂` embeddings, spatial derivatives, boundary
traces, classical `C²` profiles, and lifting Lemmas 6 and 7 onto `W22Vec`.

## Main declarations

- `W22Vec`: canonical coordinatewise `W^{2,2}((a, b); ℝ^{n_p})` carrier.
- `W22Vec.toL2`, `W22Vec.zsToL2`, `W22Vec.zss`, `W22Vec.boundaryTrace`: canonical `L₂` and
  boundary-trace maps directly on `W22Vec`.
- `W22Function.ofWkp`: canonical embedding of `W22Vec a b nₚ` into `W22Function a b nₚ`.
- `W22Vec.ofContDiffOn`: lifts classical `C²` vector profiles into `W22Vec a b nₚ`.
- `fundamental_identity_state_and_deriv_wkp`, `coupled_fundamental_representation_wkp`:
  Lemmas 6 and 7 stated directly on canonical `W22Vec`.

## Source correspondence

- Section 2.1: Sobolev space `W^{2,2}([a, b]; ℝ^{n_p})`.
- Lemma 6 (Eqs. (23)–(32)) & Lemma 7 (Eqs. (33)–(35)):
  canonical-carrier restatements on `W22Vec`.

## Formalization notes

- Requires `IsUnit (Bc * boundaryBd a b nₚ)` as in `FundamentalIdentities.lean` and `README.md`
  (`## Formalization Notes` §1).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

private lemma restrict_Ioo_eq_restrict_Icc_sob (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Icc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private lemma withLp_eq_sum_single {nₚ : ℕ} (v : Fin nₚ → ℝ) :
    WithLp.toLp 2 v = ∑ i : Fin nₚ, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma memLp_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      funext x
      exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Canonical `nₚ`-component Sobolev space `W^{2,2}((a, b); ℝ^{n_p})` defined coordinatewise
using `TauCeti.Wkp`. -/
abbrev W22Vec (a b : ℝ) (nₚ : ℕ) : Type :=
  Fin nₚ → TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2

/-- Second weak derivative vector in `L₂^{n_p}[a, b]` associated with `u : W22Vec a b nₚ`. -/
noncomputable def W22Vec.zss {a b : ℝ} {nₚ : ℕ} (u : W22Vec a b nₚ) : L2State a b nₚ :=
  let g : Fin nₚ → ℝ → ℝ := fun i ↦
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)) : ℝ → ℝ)
  have hmem_coord : ∀ i : Fin nₚ,
      MemLp (fun s ↦ g i s • EuclideanSpace.single i (1 : ℝ))
        2 (volume.restrict (Icc a b)) := by
    intro i
    have hgi : MemLp (g i) 2 (volume.restrict (Icc a b)) := by
      rw [← restrict_Ioo_eq_restrict_Icc_sob]
      exact Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)))
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))).comp_memLp' hgi
  have hmem : MemLp (fun s ↦ WithLp.toLp 2 fun i ↦ g i s) 2 (volume.restrict (Icc a b)) := by
    have hfn : (fun s ↦ WithLp.toLp 2 fun i ↦ g i s) =
        fun s ↦ ∑ i : Fin nₚ, g i s • EuclideanSpace.single i (1 : ℝ) := by
      funext s
      exact withLp_eq_sum_single (fun i ↦ g i s)
    rw [hfn]
    exact memLp_finset_sum' Finset.univ fun i _ ↦ hmem_coord i
  hmem.toLp (fun s ↦ WithLp.toLp 2 fun i ↦ g i s)

/-- Embed a canonical `u : W22Vec a b nₚ` into `L₂^{n_p}[a, b]` via its Sobolev values. -/
noncomputable def W22Vec.toL2 {a b : ℝ} {nₚ : ℕ} (u : W22Vec a b nₚ) : L2State a b nₚ :=
  let v : Fin nₚ → ℝ → ℝ := fun i ↦ (TauCeti.Wkp.value 2 (u i) : ℝ → ℝ)
  have hmem_coord : ∀ i : Fin nₚ,
      MemLp (fun s ↦ v i s • EuclideanSpace.single i (1 : ℝ))
        2 (volume.restrict (Icc a b)) := by
    intro i
    have hvi : MemLp (v i) 2 (volume.restrict (Icc a b)) := by
      rw [← restrict_Ioo_eq_restrict_Icc_sob]
      exact Lp.memLp (TauCeti.Wkp.value 2 (u i))
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))).comp_memLp' hvi
  have hmem : MemLp (fun s ↦ WithLp.toLp 2 fun i ↦ v i s) 2 (volume.restrict (Icc a b)) := by
    have hfn : (fun s ↦ WithLp.toLp 2 fun i ↦ v i s) =
        fun s ↦ ∑ i : Fin nₚ, v i s • EuclideanSpace.single i (1 : ℝ) := by
      funext s
      exact withLp_eq_sum_single (fun i ↦ v i s)
    rw [hfn]
    exact memLp_finset_sum' Finset.univ fun i _ ↦ hmem_coord i
  hmem.toLp (fun s ↦ WithLp.toLp 2 fun i ↦ v i s)

/-- Embed the weak first spatial derivative of `u : W22Vec a b nₚ` into `L₂^{n_p}[a, b]`. -/
noncomputable def W22Vec.zsToL2 {a b : ℝ} {nₚ : ℕ} (u : W22Vec a b nₚ) : L2State a b nₚ :=
  let v : Fin nₚ → ℝ → ℝ := fun i ↦
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u i)) : ℝ → ℝ)
  have hmem_coord : ∀ i : Fin nₚ,
      MemLp (fun s ↦ v i s • EuclideanSpace.single i (1 : ℝ))
        2 (volume.restrict (Icc a b)) := by
    intro i
    have hvi : MemLp (v i) 2 (volume.restrict (Icc a b)) := by
      rw [← restrict_Ioo_eq_restrict_Icc_sob]
      exact Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u i)))
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))).comp_memLp' hvi
  have hmem : MemLp (fun s ↦ WithLp.toLp 2 fun i ↦ v i s) 2 (volume.restrict (Icc a b)) := by
    have hfn : (fun s ↦ WithLp.toLp 2 fun i ↦ v i s) =
        fun s ↦ ∑ i : Fin nₚ, v i s • EuclideanSpace.single i (1 : ℝ) := by
      funext s
      exact withLp_eq_sum_single (fun i ↦ v i s)
    rw [hfn]
    exact memLp_finset_sum' Finset.univ fun i _ ↦ hmem_coord i
  hmem.toLp (fun s ↦ WithLp.toLp 2 fun i ↦ v i s)

/-- Boundary trace vector `col(z(a), z(b), z_s(a), z_s(b)) ∈ ℝ^{4 n_p}` computed directly from
the canonical Sobolev trace `TauCeti.W1p.intervalTraceL`. -/
noncomputable def W22Vec.boundaryTrace {a b : ℝ} (hab : a < b) {nₚ : ℕ}
    (u : W22Vec a b nₚ) : StateVec (4 * nₚ) :=
  WithLp.toLp 2 fun i ↦
    let blk := i.val / nₚ
    let idx : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ (by
      have : nₚ ≠ 0 := by rintro rfl; exact Fin.elim0 (i.cast (by omega))
      omega)⟩
    if blk = 0 then (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.lowerOrder 1 (u idx))).1
    else if blk = 1 then (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.lowerOrder 1 (u idx))).2
    else if blk = 2 then (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 (u idx))).1
    else (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 (u idx))).2

/-- Componentwise evaluation of `W22Vec.boundaryTrace`. -/
theorem W22Vec.boundaryTrace_apply {a b : ℝ} (hab : a < b) {nₚ : ℕ}
    (u : W22Vec a b nₚ) (i : Fin (4 * nₚ)) :
    (W22Vec.boundaryTrace hab u).ofLp i =
      let blk := i.val / nₚ
      let idx : Fin nₚ := ⟨i.val % nₚ, Nat.mod_lt _ (by
        have : nₚ ≠ 0 := by rintro rfl; exact Fin.elim0 (i.cast (by omega))
        omega)⟩
      if blk = 0 then (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.lowerOrder 1 (u idx))).1
      else if blk = 1 then (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.lowerOrder 1 (u idx))).2
      else if blk = 2 then
        (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 (u idx))).1
      else (TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 (u idx))).2 := by
  rfl

private lemma hasDerivAt_withLp_coord {nₚ : ℕ} {f : Fin nₚ → ℝ → ℝ} {f' : Fin nₚ → ℝ} {s : ℝ}
    (hf : ∀ i : Fin nₚ, HasDerivAt (f i) (f' i) s) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 fun i ↦ f i t) (WithLp.toLp 2 fun i ↦ f' i) s := by
  have hfn : (fun t ↦ WithLp.toLp 2 fun i ↦ f i t) =
      fun t ↦ ∑ i : Fin nₚ, f i t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    exact withLp_eq_sum_single (fun i ↦ f i t)
  have hder : WithLp.toLp 2 (fun i ↦ f' i) =
      ∑ i : Fin nₚ, f' i • EuclideanSpace.single i (1 : ℝ) :=
    withLp_eq_sum_single f'
  rw [hfn, hder]
  exact HasDerivAt.fun_sum fun i _ ↦ (hf i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma ac_withLp_coord {a b : ℝ} {nₚ : ℕ} {f : Fin nₚ → ℝ → ℝ}
    (hf : ∀ i : Fin nₚ, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 fun i ↦ f i t) a b := by
  have hfn : (fun t ↦ WithLp.toLp 2 fun i ↦ f i t) =
      fun t ↦ ∑ i : Fin nₚ, f i t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    exact withLp_eq_sum_single (fun i ↦ f i t)
  rw [hfn]
  have hac_term : ∀ i : Fin nₚ,
      AbsolutelyContinuousOnInterval (fun t ↦ f i t • EuclideanSpace.single i (1 : ℝ)) a b :=
    fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))).lipschitzWith.comp_absolutelyContinuousOnInterval (hf i)
  clear hfn hf
  induction Finset.univ (α := Fin nₚ) using Finset.induction_on with
  | empty =>
    simpa using
      (LipschitzWith.const (0 : StateVec nₚ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, f j t • EuclideanSpace.single j (1 : ℝ)) =
        fun t ↦ f i t • EuclideanSpace.single i (1 : ℝ) +
          ∑ j ∈ s, f j t • EuclideanSpace.single j (1 : ℝ) := by
      funext t
      exact Finset.sum_insert hi
    rw [hsum]
    exact (hac_term i).add ih

/-- Construct the `W22Function` representative bundle from a canonical Sobolev tuple
`u : W22Vec a b nₚ` on `(a, b)` (`hab : a < b`). -/
noncomputable def W22Function.ofWkp {a b : ℝ} (hab : a < b) {nₚ : ℕ}
    (u : W22Vec a b nₚ) : W22Function a b nₚ where
  z := fun s ↦ WithLp.toLp 2 fun i ↦
    TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (u i))
      (projIcc a b hab.le s)
  zs := fun s ↦ WithLp.toLp 2 fun i ↦
    TauCeti.Wkp.derivIntervalRepresentativeL hab (u i) (projIcc a b hab.le s)
  zss := W22Vec.zss u
  continuousOn_z := by
    refine Continuous.continuousOn ?_
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin nₚ ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    exact (TauCeti.W1p.intervalRepresentativeL hab
      (TauCeti.Wkp.lowerOrder 1 (u i))).continuous.comp continuous_projIcc
  continuousOn_zs := by
    refine Continuous.continuousOn ?_
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin nₚ ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    exact (TauCeti.Wkp.derivIntervalRepresentativeL hab (u i)).continuous.comp continuous_projIcc
  hasDerivAt_z := fun s hs ↦ by
    have hcoord := hasDerivAt_withLp_coord fun i ↦
      TauCeti.Wkp.hasDerivAt_intervalRepresentativeL hab (u i) hs
    simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hs)] using hcoord
  ac_zs := ac_withLp_coord fun i ↦ by
    simp_rw [TauCeti.Wkp.derivIntervalRepresentativeL_def hab (u i)]
    exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
      (TauCeti.Wkp.derivW1pL a b 2 (u i))
  ae_hasDerivAt_zs := by
    have hae_coord : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ∀ i : Fin nₚ,
        HasDerivAt (fun t ↦
          TauCeti.Wkp.derivIntervalRepresentativeL hab (u i) (projIcc a b hab.le t))
          ((TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)) : ℝ → ℝ) s) s := by
      rw [ae_all_iff]
      intro i
      have h1 := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab
        (TauCeti.Wkp.derivW1pL a b 2 (u i))
      rw [uIoc_of_le hab.le] at h1
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h1] with s hs_ioc hs_ioo
      simp_rw [TauCeti.Wkp.derivIntervalRepresentativeL_def hab (u i)]
      exact hs_ioc (Ioo_subset_Ioc_self hs_ioo)
    have hae_zss : (W22Vec.zss u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Ioo a b)]
        fun s ↦ WithLp.toLp 2 fun i ↦
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)) : ℝ → ℝ) s := by
      rw [restrict_Ioo_eq_restrict_Icc_sob]
      dsimp only [W22Vec.zss]
      exact MemLp.coeFn_toLp _
    filter_upwards [hae_coord, hae_zss] with s hs_der hs_zss
    rw [hs_zss]
    exact hasDerivAt_withLp_coord hs_der

@[simp]
theorem W22Function.ofWkp_z {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) (s : ℝ) :
    (W22Function.ofWkp hab u).z s = WithLp.toLp 2 fun i ↦
      TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (u i))
        (projIcc a b hab.le s) := by
  rfl

@[simp]
theorem W22Function.ofWkp_zs {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) (s : ℝ) :
    (W22Function.ofWkp hab u).zs s = WithLp.toLp 2 fun i ↦
      TauCeti.Wkp.derivIntervalRepresentativeL hab (u i) (projIcc a b hab.le s) := by
  rfl

@[simp]
theorem W22Function.ofWkp_zss {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) :
    (W22Function.ofWkp hab u).zss = W22Vec.zss u := by
  rfl

theorem W22Function.ofWkp_toL2 {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) :
    (W22Function.ofWkp hab u).toL2 = W22Vec.toL2 u := by
  refine Lp.ext ?_
  have h1 := (W22Function.ofWkp hab u).toL2_ae_eq
  have h2 : (W22Vec.toL2 u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Icc a b)]
      fun s ↦ WithLp.toLp 2 fun i ↦ (TauCeti.Wkp.value 2 (u i) : ℝ → ℝ) s := by
    dsimp only [W22Vec.toL2]
    exact MemLp.coeFn_toLp _
  have h3 : ∀ᵐ s ∂(volume.restrict (Icc a b)), ∀ i : Fin nₚ,
      (TauCeti.Wkp.value 2 (u i) : ℝ → ℝ) s =
        TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (u i))
          (projIcc a b hab.le s) := by
    rw [ae_all_iff]
    intro i
    rw [← restrict_Ioo_eq_restrict_Icc_sob, ← TauCeti.Wkp.value_lowerOrder_one (u i)]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (u i))
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  rw [hs1, hs2]
  ext i
  exact (hs3 i).symm

theorem W22Function.ofWkp_zsToL2 {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) :
    (W22Function.ofWkp hab u).zsToL2 = W22Vec.zsToL2 u := by
  refine Lp.ext ?_
  have h1 := (W22Function.ofWkp hab u).zsToL2_ae_eq
  have h2 : (W22Vec.zsToL2 u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Icc a b)]
      fun s ↦ WithLp.toLp 2 fun i ↦
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u i)) : ℝ → ℝ) s := by
    dsimp only [W22Vec.zsToL2]
    exact MemLp.coeFn_toLp _
  have h3 : ∀ᵐ s ∂(volume.restrict (Icc a b)), ∀ i : Fin nₚ,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u i)) : ℝ → ℝ) s =
        TauCeti.Wkp.derivIntervalRepresentativeL hab (u i) (projIcc a b hab.le s) := by
    rw [ae_all_iff]
    intro i
    rw [← restrict_Ioo_eq_restrict_Icc_sob]
    exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab (u i)
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  rw [hs1, hs2]
  ext i
  exact (hs3 i).symm

@[simp]
theorem W22Function.ofWkp_boundaryTrace {a b : ℝ} (hab : a < b) {nₚ : ℕ} (u : W22Vec a b nₚ) :
    (W22Function.ofWkp hab u).boundaryTrace = W22Vec.boundaryTrace hab u := by
  ext i
  rw [W22Function.boundaryTrace_apply, W22Vec.boundaryTrace_apply]
  dsimp only
  simp only [W22Function.ofWkp_z, W22Function.ofWkp_zs, WithLp.ofLp_toLp,
    projIcc_of_mem hab.le (left_mem_Icc.2 hab.le),
    projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
  simp_rw [TauCeti.Wkp.derivIntervalRepresentativeL_def hab]
  split_ifs
  · exact (congrArg Prod.fst
      (TauCeti.W1p.intervalTraceL_apply hab (TauCeti.Wkp.lowerOrder 1 _))).symm
  · exact (congrArg Prod.snd
      (TauCeti.W1p.intervalTraceL_apply hab (TauCeti.Wkp.lowerOrder 1 _))).symm
  · exact (congrArg Prod.fst
      (TauCeti.W1p.intervalTraceL_apply hab (TauCeti.Wkp.derivW1pL a b 2 _))).symm
  · exact (congrArg Prod.snd
      (TauCeti.W1p.intervalTraceL_apply hab (TauCeti.Wkp.derivW1pL a b 2 _))).symm

theorem W22Vec.zss_ae_eq_iteratedGradient {a b : ℝ} {nₚ : ℕ} (u : W22Vec a b nₚ) :
    (W22Vec.zss u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ WithLp.toLp 2 fun i ↦ TauCeti.Wkp.iteratedGradient 1 (u i) s 1 := by
  have h1 : (W22Vec.zss u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ WithLp.toLp 2 fun i ↦
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)) : ℝ → ℝ) s := by
    rw [restrict_Ioo_eq_restrict_Icc_sob]
    dsimp only [W22Vec.zss]
    exact MemLp.coeFn_toLp _
  have h2 : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ∀ i : Fin nₚ,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 (u i)) : ℝ → ℝ) s =
        TauCeti.Wkp.iteratedGradient 1 (u i) s 1 := by
    rw [ae_all_iff]
    intro i
    exact TauCeti.Wkp.gradient_derivW1pL_ae (u i)
  filter_upwards [h1, h2] with s hs1 hs2
  rw [hs1]
  ext i
  exact hs2 i

/-- Construct a `W22Vec` element from a classical `C²` spatial profile `f : ℝ → StateVec nₚ` on
`(a, b)`. -/
theorem W22Vec.ofContDiffOn {a b : ℝ} (hab : a < b) {nₚ : ℕ} (f : ℝ → StateVec nₚ)
    (hc : ∀ i : Fin nₚ, ContDiffOn ℝ 2 (fun s ↦ (f s).ofLp i) (Ioo a b))
    (h0 : ∀ i : Fin nₚ, ContinuousOn (fun s ↦ (f s).ofLp i) (Icc a b))
    (h1 : ∀ i : Fin nₚ, ContinuousOn (deriv fun s ↦ (f s).ofLp i) (Icc a b))
    (h2 : ∀ i : Fin nₚ, MemLp (iteratedDeriv 2 fun s ↦ (f s).ofLp i) 2
      (volume.restrict (Ioo a b))) :
    ∃ u : W22Vec a b nₚ,
      (∀ s ∈ Icc a b, (W22Function.ofWkp hab u).z s = f s) ∧
      (∀ s ∈ Icc a b, (W22Function.ofWkp hab u).zs s =
        WithLp.toLp 2 fun i ↦ deriv (fun t ↦ (f t).ofLp i) s) ∧
      (W22Vec.zss u : ℝ → StateVec nₚ) =ᵐ[volume.restrict (Ioo a b)]
        fun s ↦ WithLp.toLp 2 fun i ↦ iteratedDeriv 2 (fun t ↦ (f t).ofLp i) s := by
  have hex : ∀ i : Fin nₚ, ∃ wi : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      TauCeti.Wkp.value 2 wi =ᵐ[volume.restrict (Ioo a b)] (fun s ↦ (f s).ofLp i) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 wi) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        deriv (fun s ↦ (f s).ofLp i) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 wi x 1) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 2 (fun s ↦ (f s).ofLp i) := fun i ↦
    TauCeti.Wkp.exists_two_of_contDiffOn (hc i)
      ((h0 i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2)
      ((h1 i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2)
      (h2 i)
  choose u hu0 hu1 hu2 using hex
  refine ⟨u, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · ext i
    have hae : (fun t ↦ TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (u i))
        (projIcc a b hab.le t)) =ᵐ[volume.restrict (Icc a b)] fun t ↦ (f t).ofLp i := by
      rw [← restrict_Ioo_eq_restrict_Icc_sob]
      exact (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 (u i))).symm.trans
        (by simpa only [TauCeti.Wkp.value_lowerOrder_one] using hu0 i)
    have hcont1 : ContinuousOn (fun t ↦ TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 (u i)) (projIcc a b hab.le t)) (Icc a b) :=
      ((TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 (u i))).continuous.comp continuous_projIcc).continuousOn
    have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hcont1 (h0 i)
    rw [W22Function.ofWkp_z, WithLp.ofLp_toLp]
    exact heq hs
  · ext i
    have hae : (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (u i)
        (projIcc a b hab.le t)) =ᵐ[volume.restrict (Icc a b)]
        deriv (fun t ↦ (f t).ofLp i) := by
      rw [← restrict_Ioo_eq_restrict_Icc_sob]
      exact (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab
        (u i)).symm.trans (hu1 i)
    have hcont1 : ContinuousOn (fun t ↦
        TauCeti.Wkp.derivIntervalRepresentativeL hab (u i) (projIcc a b hab.le t)) (Icc a b) :=
      ((TauCeti.Wkp.derivIntervalRepresentativeL hab (u i)).continuous.comp
        continuous_projIcc).continuousOn
    have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hcont1 (h1 i)
    rw [W22Function.ofWkp_zs, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    exact heq hs
  · have hcoord : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ∀ i : Fin nₚ,
        TauCeti.Wkp.iteratedGradient 1 (u i) s 1 =
          iteratedDeriv 2 (fun t ↦ (f t).ofLp i) s := by
      rw [ae_all_iff]
      exact hu2
    filter_upwards [W22Vec.zss_ae_eq_iteratedGradient u, hcoord] with s hs1 hs2
    rw [hs1]
    ext i
    exact hs2 i

/-- **Lemma 6 (Eqs. (23)–(32)) on canonical `TauCeti.Wkp`**:
For any `x ∈ ℝ^{n_o}` and `u ∈ W^{2,2}((a, b); ℝ^{n_p})` satisfying `B_c z_b = 0` with `B_c B_d`
invertible, `[x; u] = 𝒫_{I, 0, 0, 0, G₁, G₂} [x; u_{ss}]` and
`[x; u_s] = 𝒫_{I, 0, 0, 0, G₃, G₄} [x; u_{ss}]`. -/
theorem fundamental_identity_state_and_deriv_wkp {a b : ℝ} (hab : a < b) {nₒ nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ)
    (hBd : IsUnit (Bc * boundaryBd a b nₚ))
    (x : StateVec nₒ) (u : W22Vec a b nₚ)
    (hbc : Bc.toEuclideanLin (W22Vec.boundaryTrace hab u) = 0) :
    WithLp.toLp 2 (x, W22Vec.toL2 u) =
        piOp hab.le (fundamentalStatePIParams a b nₒ nₚ Bc) (WithLp.toLp 2 (x, W22Vec.zss u)) ∧
      WithLp.toLp 2 (x, W22Vec.zsToL2 u) =
        piOp hab.le (fundamentalDerivPIParams a b nₒ nₚ Bc)
          (WithLp.toLp 2 (x, W22Vec.zss u)) := by
  have hbc' : Bc.toEuclideanLin (W22Function.ofWkp hab u).boundaryTrace = 0 := by
    rwa [W22Function.ofWkp_boundaryTrace]
  have hid := fundamental_identity_state_and_deriv hab.le Bc hBd x (W22Function.ofWkp hab u) hbc'
  simpa only [W22Function.ofWkp_toL2, W22Function.ofWkp_zsToL2, W22Function.ofWkp_zss] using hid

/-- **Lemma 7 (Eqs. (33)–(35)) on canonical `TauCeti.Wkp`**:
For any `x ∈ ℝ^{n_o}` and `u ∈ W^{2,2}((a, b); ℝ^{n_p})` satisfying `B_c z_b = 0` with `B_c B_d`
invertible, `\bar{\mathbf{A}} [x; u] = 𝒫_{U, V₁, V₂, Y, W₁, W₂} [x; u_{ss}]`. -/
theorem coupled_fundamental_representation_wkp {a b : ℝ} (hab : a < b)
    {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (x : StateVec nₒ) (u : W22Vec a b nₚ)
    (hbc : sys.Bc.toEuclideanLin (W22Vec.boundaryTrace hab u) = 0) :
    sys.coupledOpApply x (W22Function.ofWkp hab u) =
      piOp hab.le sys.coupledPIParams (WithLp.toLp 2 (x, W22Vec.zss u)) := by
  have hbc' : sys.Bc.toEuclideanLin (W22Function.ofWkp hab u).boundaryTrace = 0 := by
    rwa [W22Function.ofWkp_boundaryTrace]
  simpa only [W22Function.ofWkp_zss] using
    coupled_fundamental_representation hab.le sys hBd x (W22Function.ofWkp hab u) hbc'

end

end Papers.arxiv_1812_07186
