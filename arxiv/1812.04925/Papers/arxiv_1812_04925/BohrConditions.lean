module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.HardyMainTheorem
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Gap Conditions, Quantitative Bohr's Theorem, and $\mathcal{D}_\infty(\lambda)$ Normed Structure

Formalization of the normed vector space structure on $\mathcal{D}_\infty(\lambda)$
(`main.tex:730`), Remark 4.1 Part 1 (`main.tex:583`), Maestre's characterization of $(BC)$
(Eq. (28), `main.tex:724–727`), Theorem 4.2 (`main.tex:599–605`), Corollary 4.3
(`main.tex:613–617`), Theorem 4.4 (`main.tex:626–630`), and Theorem 4.6 (Eq. (26),
`main.tex:640–653`) of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series*
(`arXiv:1812.04925v2`).

## Main declarations

- `DInfty.toDInftyExt_eqOn_seriesSum`, `dInftySubmodule`, `normedAddCommGroupDInfty`,
  `normedSpaceDInfty`
- `norm_partialSumOp_le_min_gap`
- `satisfiesLandauCondition_of_satisfiesBohrCondition`,
  `bohrExponent_lt_top_of_satisfiesBohrCondition`
- `SatisfiesMaestreCondition`, `satisfiesBohrCondition_iff_maestre`
- `norm_partialSumOp_le_exp_of_landau`, `hasBohrProperty_of_satisfiesLandauCondition`,
  `norm_partialSum_le_on_shiftedRightHalfPlane_of_landau`
- `norm_partialSumOp_le_mul_of_bohr`, `norm_partialSumOp_le_rpow_of_polyGap`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 4 (Remark 4.1, Theorems 4.2, 4.4, 4.6, Corollary 4.3,
  Eq. (26), lines 581–653) and Section 5 (Eq. (28), lines 724–730).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

/-! ### Normed space structure on $\mathcal{D}_\infty(\lambda)$ (`main.tex:730`) -/

lemma DInfty.toDInftyExt_eqOn_seriesSum {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInfty lam) :
    EqOn (D.toDInftyExt hlam).extFun (seriesSum lam D.1) rightHalfPlane := by
  have h : HasBoundedHolomorphicExtOn lam D.1 0 (seriesSum lam D.1) :=
    ⟨⟨differentiableOn_seriesSum_of_bounded hlam D.2, D.2.2⟩,
      0, le_rfl, fun s hs ↦ (D.2.1 s hs).tendsto_partialSum⟩
  exact ((D.toDInftyExt hlam).eqOn_extFun h).symm

/-- Submodule structure of $\mathcal{D}_\infty(\lambda)$ inside $\mathbb{N} \to \mathbb{C}$. -/
def dInftySubmodule (lam : ℕ → ℝ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | InDInfty lam a}
  zero_mem' := ⟨fun _ _ ↦ ⟨0, tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by
    simp [partialSum_def]⟩, 0, le_rfl, fun s _ ↦ by
    have h0 : seriesSum lam (0 : ℕ → ℂ) s = 0 :=
      ConvergesAt.seriesSum_eq (tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by
        simp [partialSum_def])
    simp [h0]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨hca, Ma, hMa0, hMa⟩ := ha
    obtain ⟨hcb, Mb, hMb0, hMb⟩ := hb
    have hps : ∀ N s, partialSum lam (a + b) N s =
        partialSum lam a N s + partialSum lam b N s := fun N s ↦ by
      simp [partialSum_def, add_mul, Finset.sum_add_distrib]
    refine ⟨fun s hs ↦ ⟨seriesSum lam a s + seriesSum lam b s, ?_⟩, Ma + Mb, by positivity,
      fun s hs ↦ ?_⟩
    · simp_rw [hps]; exact (hca s hs).tendsto_partialSum.add (hcb s hs).tendsto_partialSum
    · have hsum_eq : seriesSum lam (a + b) s = seriesSum lam a s + seriesSum lam b s :=
        ConvergesAt.seriesSum_eq (by
          simp_rw [hps]; exact (hca s hs).tendsto_partialSum.add (hcb s hs).tendsto_partialSum)
      rw [hsum_eq]
      exact (norm_add_le _ _).trans (add_le_add (hMa s hs) (hMb s hs))
  smul_mem' c {a} ha := by
    obtain ⟨hca, Ma, hMa0, hMa⟩ := ha
    have hps : ∀ N s, partialSum lam (c • a) N s = c * partialSum lam a N s := fun N s ↦ by
      simp [partialSum_def, mul_assoc, Finset.mul_sum]
    refine ⟨fun s hs ↦ ⟨c * seriesSum lam a s, ?_⟩, ‖c‖ * Ma, by positivity, fun s hs ↦ ?_⟩
    · simp_rw [hps]; exact tendsto_const_nhds.mul (hca s hs).tendsto_partialSum
    · have hsum_eq : seriesSum lam (c • a) s = c * seriesSum lam a s :=
        ConvergesAt.seriesSum_eq (by
          simp_rw [hps]; exact tendsto_const_nhds.mul (hca s hs).tendsto_partialSum)
      rw [hsum_eq, norm_mul]
      exact mul_le_mul_of_nonneg_left (hMa s hs) (norm_nonneg c)

noncomputable instance instAddCommGroupDInfty (lam : ℕ → ℝ) : AddCommGroup (DInfty lam) where
  zero := ⟨0, (dInftySubmodule lam).zero_mem⟩
  add x y := ⟨x.1 + y.1, (dInftySubmodule lam).add_mem x.2 y.2⟩
  neg x := ⟨-x.1, (dInftySubmodule lam).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (dInftySubmodule lam).sub_mem x.2 y.2⟩
  nsmul n x := ⟨n • x.1, (dInftySubmodule lam).nsmul_mem x.2 n⟩
  zsmul n x := ⟨n • x.1, by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    exact (dInftySubmodule lam).smul_mem (n : ℂ) x.2⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

noncomputable instance instModuleDInfty (lam : ℕ → ℝ) : Module ℂ (DInfty lam) where
  smul c x := ⟨c • x.1, (dInftySubmodule lam).smul_mem c x.2⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

@[simp] lemma DInfty.coe_zero (lam : ℕ → ℝ) : (0 : DInfty lam).1 = 0 := rfl

@[simp] lemma DInfty.coe_add {lam : ℕ → ℝ} (D₁ D₂ : DInfty lam) :
    (D₁ + D₂).1 = D₁.1 + D₂.1 := rfl

@[simp] lemma DInfty.coe_smul {lam : ℕ → ℝ} (c : ℂ) (D : DInfty lam) :
    (c • D).1 = c • D.1 := rfl

@[simp] lemma DInfty.coe_neg {lam : ℕ → ℝ} (D : DInfty lam) :
    (-D).1 = -D.1 := rfl

@[simp] lemma DInfty.coe_sub {lam : ℕ → ℝ} (D₁ D₂ : DInfty lam) :
    (D₁ - D₂).1 = D₁.1 - D₂.1 := rfl

/-- The canonical $\mathbb{C}$-linear isometric embedding
$\mathcal{D}_\infty(\lambda) \hookrightarrow \mathcal{D}_\infty^{ext}(\lambda)$. -/
noncomputable def DInfty.toDInftyExtLinearMap {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    DInfty lam →ₗ[ℂ] DInftyExt lam where
  toFun := DInfty.toDInftyExt hlam
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma DInfty.toDInftyExt_injective {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    Function.Injective (DInfty.toDInftyExt hlam) := fun _ _ h ↦
  Subtype.ext (congr_arg (fun x : DInftyExt lam ↦ x.1) h)

lemma DInfty.norm_nonneg {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) :
    0 ≤ DInfty.norm hlam D :=
  (D.toDInftyExt hlam).norm_nonneg

lemma DInfty.norm_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    DInfty.norm hlam 0 = 0 := by
  have h0 : (0 : DInfty lam).toDInftyExt hlam = 0 := Subtype.ext rfl
  rw [DInfty.norm_def, h0, DInftyExt.norm_zero]

lemma DInfty.norm_add_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D₁ D₂ : DInfty lam) :
    DInfty.norm hlam (D₁ + D₂) ≤ DInfty.norm hlam D₁ + DInfty.norm hlam D₂ := by
  have hadd : (D₁ + D₂).toDInftyExt hlam = D₁.toDInftyExt hlam + D₂.toDInftyExt hlam :=
    Subtype.ext rfl
  rw [DInfty.norm_def, hadd]
  exact DInftyExt.norm_add_le _ _

lemma DInfty.norm_smul {lam : ℕ → ℝ} (hlam : IsFrequency lam) (c : ℂ) (D : DInfty lam) :
    DInfty.norm hlam (c • D) = ‖c‖ * DInfty.norm hlam D := by
  have hsm : (c • D).toDInftyExt hlam = c • D.toDInftyExt hlam := Subtype.ext rfl
  rw [DInfty.norm_def, hsm]
  exact DInftyExt.norm_smul c _

lemma DInfty.eq_zero_of_norm_eq_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam) {D : DInfty lam}
    (hD : DInfty.norm hlam D = 0) : D = 0 :=
  DInfty.toDInftyExt_injective hlam (DInftyExt.eq_zero_of_norm_eq_zero hlam hD)

/-- Norm on $\mathcal{D}_\infty(\lambda)$ induced by `DInfty.norm`. -/
@[instance_reducible]
noncomputable def dInftyNormInst {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    Norm (DInfty lam) := ⟨DInfty.norm hlam⟩

lemma dInftyNormedSpaceCore {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    let := dInftyNormInst hlam
    NormedSpace.Core ℂ (DInfty lam) :=
  let := dInftyNormInst hlam
  { norm_eq_zero_iff := fun _ ↦
      ⟨DInfty.eq_zero_of_norm_eq_zero hlam, fun h ↦ h ▸ DInfty.norm_zero hlam⟩
    norm_smul := DInfty.norm_smul hlam
    norm_triangle := DInfty.norm_add_le hlam
    norm_nonneg := DInfty.norm_nonneg hlam }

/-- Normed $\mathbb{C}$-space structure on $\mathcal{D}_\infty(\lambda)$ induced by the
isometric embedding into $\mathcal{D}_\infty^{ext}(\lambda)$ (`main.tex:730`). -/
@[instance_reducible]
noncomputable def normedAddCommGroupDInfty {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    NormedAddCommGroup (DInfty lam) :=
  let := dInftyNormInst hlam
  NormedAddCommGroup.ofCore (dInftyNormedSpaceCore hlam)

/-- Complex normed vector space structure on $\mathcal{D}_\infty(\lambda)$. -/
@[instance_reducible]
noncomputable def normedSpaceDInfty {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    let := normedAddCommGroupDInfty hlam
    NormedSpace ℂ (DInfty lam) :=
  let := dInftyNormInst hlam
  let := normedAddCommGroupDInfty hlam
  NormedSpace.ofCore (dInftyNormedSpaceCore hlam)

@[simp] lemma dInfty_norm_eq {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) :
    let := normedAddCommGroupDInfty hlam
    ‖D‖ = DInfty.norm hlam D := by
  let := normedAddCommGroupDInfty hlam
  rfl

/-- The canonical $\mathbb{C}$-linear isometry
$\mathcal{D}_\infty(\lambda) \to \mathcal{D}_\infty^{ext}(\lambda)$. -/
noncomputable def DInfty.toDInftyExtLinearIsometry {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    let := normedAddCommGroupDInfty hlam
    let := normedSpaceDInfty hlam
    let := normedAddCommGroupDInftyExt hlam
    let := normedSpaceDInftyExt hlam
    DInfty lam →ₗᵢ[ℂ] DInftyExt lam :=
  let := normedAddCommGroupDInfty hlam
  let := normedSpaceDInfty hlam
  let := normedAddCommGroupDInftyExt hlam
  let := normedSpaceDInftyExt hlam
  { toFun := DInfty.toDInftyExt hlam
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    norm_map' := fun D ↦ by
      change (D.toDInftyExt hlam).norm = DInfty.norm hlam D
      exact (DInfty.norm_def hlam D).symm }

/-! ### Single-point frequency insertion reduction (`main.tex:606`) -/

/-- Variant of Theorem 3.2 replacing $\lambda_{N+1}$ by $\lambda_N + 1$ and the gap
$\lambda_{N+1} - \lambda_N$ by $\min(1, \lambda_{N+1} - \lambda_N)$ via inserting a dummy
frequency at $\lambda_N + 1$ with zero coefficient whenever $\lambda_{N+1} - \lambda_N > 1$. -/
theorem norm_partialSumOp_le_min_gap {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) (N : ℕ) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    (partialSumOp hlam N D).norm ≤
      3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
        ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k * D.norm := by
  have hgap : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hlamN_nn : 0 ≤ lam N := hlam.nonneg N
  have hgam : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_nn : 0 ≤ D.norm := D.norm_nonneg
  by_cases hle1 : lam (N + 1) - lam N ≤ 1
  · have hmin : min 1 (lam (N + 1) - lam N) = lam (N + 1) - lam N := min_eq_right hle1
    rw [hmin]
    have hbase : lam (N + 1) / (lam (N + 1) - lam N) ≤ (lam N + 1) / (lam (N + 1) - lam N) :=
      div_le_div_of_nonneg_right (by linarith) hgap.le
    have hrpow : (lam (N + 1) / (lam (N + 1) - lam N)) ^ k ≤
        ((lam N + 1) / (lam (N + 1) - lam N)) ^ k :=
      Real.rpow_le_rpow (div_nonneg (hlam.nonneg (N + 1)) hgap.le) hbase hk0.le
    calc (partialSumOp hlam N D).norm
        ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
            (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm :=
          norm_partialSumOp_le hlam D N hk0 hk1
      _ ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
            ((lam N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by gcongr
  · push Not at hle1
    have hmin : min 1 (lam (N + 1) - lam N) = 1 := min_eq_left hle1.le
    rw [hmin, div_one]
    let lam' : ℕ → ℝ := fun m ↦
      if m ≤ N then lam m else if m = N + 1 then lam N + 1 else lam (m - 1)
    let a' : ℕ → ℂ := fun m ↦
      if m ≤ N then D.1 m else if m = N + 1 then 0 else D.1 (m - 1)
    have hlam' : IsFrequency lam' := by
      refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
      · dsimp [lam']
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
        · exact hlam.strictMono hij
        · exact lt_of_le_of_lt (hlam.strictMono.monotone h1) (by linarith)
        · have : N + 1 ≤ j - 1 := by omega
          exact lt_of_le_of_lt (hlam.strictMono.monotone h1)
            (lt_of_lt_of_le (by linarith) (hlam.strictMono.monotone this))
        · omega
        · omega
        · have : N + 1 ≤ j - 1 := by omega
          exact lt_of_lt_of_le (by linarith) (hlam.strictMono.monotone this)
        · omega
        · omega
        · exact hlam.strictMono (by omega)
      · simp [lam', hlam.nonneg 0]
      · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
        obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop B
        refine ⟨max (M₀ + 1) (N + 2), fun m hm ↦ ?_⟩
        have hm1 : ¬ m ≤ N := by omega
        have hm2 : m ≠ N + 1 := by omega
        dsimp [lam']; simp only [hm1, hm2, ↓reduceIte]
        exact hM₀ (m - 1) (by omega)
    have hps_eq : ∀ M ≥ N + 1, ∀ s : ℂ, partialSum lam' a' M s = partialSum lam D.1 (M - 1) s := by
      intro M hM s
      induction M, hM using Nat.le_induction with
      | base =>
        rw [partialSum_def, Finset.sum_range_succ]
        have h1 : a' (N + 1) * Complex.exp (-(lam' (N + 1) : ℂ) * s) = 0 := by
          simp [a', show ¬ N + 1 ≤ N by omega]
        rw [h1, add_zero, Nat.add_sub_cancel, partialSum_def]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        simp [lam', a', hnN]
      | succ K hK ih =>
        rw [partialSum_def, Finset.sum_range_succ, ← partialSum_def, ih]
        have hK_eq : K + 1 - 1 = (K - 1) + 1 := by omega
        have hK_id : (K - 1) + 1 = K := by omega
        rw [hK_eq]
        conv_rhs => rw [partialSum_def, Finset.sum_range_succ, ← partialSum_def]
        congr 1
        have h1 : ¬ K + 1 ≤ N := by omega
        have hKN : K ≠ N := by omega
        simp [lam', a', h1, hKN, hK_id]
    obtain ⟨⟨s₀, _, _⟩, f, hf_bh, σ₀, hσ₀0, hsum⟩ := D.2
    have ha'_in : InDInftyExt lam' a' := by
      let s₁ : ℂ := ((max s₀.re σ₀ + 1 : ℝ) : ℂ)
      have hs₁_gt : σ₀ < s₁.re := by simp only [s₁, ofReal_re]; linarith [le_max_right s₀.re σ₀]
      refine ⟨⟨s₁, f s₁, ?_⟩, f, hf_bh, σ₀, hσ₀0, fun s hs ↦ ?_⟩
      · refine (tendsto_add_atTop_iff_nat (N + 1)).mp ?_
        refine ((hsum s₁ hs₁_gt).comp (tendsto_add_atTop_nat N)).congr fun K ↦ ?_
        simp only [Function.comp_apply]
        rw [hps_eq (K + (N + 1)) (by omega), show K + (N + 1) - 1 = K + N by omega]
      · refine (tendsto_add_atTop_iff_nat (N + 1)).mp ?_
        refine ((hsum s hs).comp (tendsto_add_atTop_nat N)).congr fun K ↦ ?_
        simp only [Function.comp_apply]
        rw [hps_eq (K + (N + 1)) (by omega), show K + (N + 1) - 1 = K + N by omega]
    let D' : DInftyExt lam' := ⟨a', ha'_in⟩
    have hext_eq : EqOn D'.extFun D.extFun rightHalfPlane := by
      have h1 : HasBoundedHolomorphicExtOn lam' a' 0 D.extFun :=
        ⟨D.isBoundedHolomorphicOn_extFun, σ₀, hσ₀0, fun s hs ↦ by
          refine (tendsto_add_atTop_iff_nat (N + 1)).mp ?_
          have heq_f : f s = D.extFun s :=
            D.eqOn_extFun ⟨hf_bh, σ₀, hσ₀0, hsum⟩ (lt_of_le_of_lt hσ₀0 hs)
          rw [← heq_f]
          refine ((hsum s hs).comp (tendsto_add_atTop_nat N)).congr fun K ↦ ?_
          simp only [Function.comp_apply]
          rw [hps_eq (K + (N + 1)) (by omega), show K + (N + 1) - 1 = K + N by omega]⟩
      exact (D'.eqOn_extFun h1).symm
    have hnorm_D' : D'.norm = D.norm := by
      refine le_antisymm ?_ ?_
      · exact D'.norm_le_of_forall_norm_le D.norm_nonneg fun s hs ↦ by
          rw [hext_eq hs]; exact D.norm_extFun_apply_le hs
      · exact D.norm_le_of_forall_norm_le D'.norm_nonneg fun s hs ↦ by
          rw [← hext_eq hs]; exact D'.norm_extFun_apply_le hs
    have hnorm_S' : (partialSumOp hlam' N D').norm = (partialSumOp hlam N D).norm := by
      have hpsN : ∀ s : ℂ, partialSum lam' D'.1 N s = partialSum lam D.1 N s := fun s ↦ by
        simp only [partialSum_def]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        simp [D', lam', a', hnN]
      refine le_antisymm ?_ ?_
      · refine (partialSumOp hlam' N D').norm_le_of_forall_norm_le
          (partialSumOp hlam N D).norm_nonneg fun s hs ↦ ?_
        rw [partialSumOp_extFun_eqOn hlam' N D' hs, hpsN, ← partialSumOp_extFun_eqOn hlam N D hs]
        exact (partialSumOp hlam N D).norm_extFun_apply_le hs
      · refine (partialSumOp hlam N D).norm_le_of_forall_norm_le
          (partialSumOp hlam' N D').norm_nonneg fun s hs ↦ ?_
        rw [partialSumOp_extFun_eqOn hlam N D hs, ← hpsN, ← partialSumOp_extFun_eqOn hlam' N D' hs]
        exact (partialSumOp hlam' N D').norm_extFun_apply_le hs
    have hbnd' := norm_partialSumOp_le hlam' D' N hk0 hk1
    have hlam'N1 : lam' (N + 1) = lam N + 1 := by
      simp [lam', show ¬ N + 1 ≤ N by omega]
    have hlam'N : lam' N = lam N := by simp [lam']
    rw [hnorm_S', hnorm_D', hlam'N1, hlam'N, add_sub_cancel_left, div_one] at hbnd'
    exact hbnd'

/-! ### Relations between $(BC)$, $(LC)$, $L(\lambda) < \infty$, and Maestre's condition -/

/-- **Remark 4.1, Part 1a (`main.tex:583`)**: Bohr's gap condition $(BC)$ implies
Landau's gap condition $(LC)$. -/
theorem satisfiesLandauCondition_of_satisfiesBohrCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hBC : SatisfiesBohrCondition lam) : SatisfiesLandauCondition lam := by
  obtain ⟨l, _, hBC'⟩ := hBC
  obtain ⟨C₀, hC₀, hgap⟩ := hBC' 1 zero_lt_one
  intro δ hδ
  let u : ℝ := (l + 1) / δ
  let c : ℝ := Real.exp (-(u ^ 2 / 2))
  refine ⟨C₀ * c, mul_pos hC₀ (Real.exp_pos _), fun n ↦ ?_⟩
  have h1 : (l + 1) * lam n ≤ Real.exp (δ * lam n) + u ^ 2 / 2 := by
    have hx_nn : 0 ≤ δ * lam n := mul_nonneg hδ.le (hlam.nonneg n)
    have h_exp_ge := Real.sum_le_exp_of_nonneg hx_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h_exp_ge
    have h_quad : (δ * lam n) * u ≤ (δ * lam n) ^ 2 / 2 + u ^ 2 / 2 := by
      have hsq : 0 ≤ (δ * lam n - u) ^ 2 := sq_nonneg _
      linarith
    have h_eq : (δ * lam n) * u = (l + 1) * lam n := by
      dsimp [u]; field_simp [hδ.ne']
    linarith
  have hexp_le : c * Real.exp (-Real.exp (δ * lam n)) ≤ Real.exp (-(l + 1) * lam n) := by
    dsimp [c]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc C₀ * c * Real.exp (-Real.exp (δ * lam n))
      = C₀ * (c * Real.exp (-Real.exp (δ * lam n))) := by ring
    _ ≤ C₀ * Real.exp (-(l + 1) * lam n) := mul_le_mul_of_nonneg_left hexp_le hC₀.le
    _ ≤ lam (n + 1) - lam n := hgap n

/-- **Remark 4.1, Part 1b (`main.tex:583`)**: Bohr's gap condition $(BC)$ implies
$L(\lambda) < \infty$. -/
theorem bohrExponent_lt_top_of_satisfiesBohrCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hBC : SatisfiesBohrCondition lam) : bohrExponent lam < ⊤ := by
  obtain ⟨l, _, hBC'⟩ := hBC
  obtain ⟨C₀, hC₀, hgap⟩ := hBC' 1 zero_lt_one
  have hcount : ∀ n : ℕ, (n : ℝ) * (C₀ * Real.exp (-(l + 1) * lam n)) ≤ lam n := by
    intro n
    induction n with
    | zero => simp [hlam.nonneg 0]
    | succ m ih =>
      have h1 : (m : ℝ) * (C₀ * Real.exp (-(l + 1) * lam (m + 1))) ≤
          (m : ℝ) * (C₀ * Real.exp (-(l + 1) * lam m)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le) (Nat.cast_nonneg m)
        nlinarith [hlam.strictMono (Nat.lt_succ_self m)]
      have h2 := hgap m
      have h3 : C₀ * Real.exp (-(l + 1) * lam (m + 1)) ≤ C₀ * Real.exp (-(l + 1) * lam m) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le
        nlinarith [hlam.strictMono (Nat.lt_succ_self m)]
      have h4 : C₀ * Real.exp (-(l + 1) * lam (m + 1)) ≤ lam (m + 1) - lam m := h3.trans h2
      push_cast
      linarith
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop 1
  let B : ℝ := max 1 (|Real.log C₀⁻¹| + (l + 2) + 1)
  have hbound : ∀ N ≥ max N₀ 1, bohrExponentTerm lam N ≤ ((B : ℝ) : EReal) := by
    intro N hN
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hlam_ge1 : 1 ≤ lam N := hN₀ N ((le_max_left N₀ 1).trans hN)
    have hlam_pos : 0 < lam N := by linarith
    rw [bohrExponentTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos)]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [div_le_iff₀ hlam_pos]
    have hN_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      linarith
    have hcnt := hcount N
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_pos : 0 < (N : ℝ) * (C₀ * Real.exp (-(l + 1) * lam N)) := by positivity
    have hlog := Real.log_le_log hmul_pos hcnt
    rw [Real.log_mul hN_pos.ne' (by positivity), Real.log_mul hC₀.ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    have hlam_le_exp : lam N ≤ Real.exp (lam N) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hlog_lam : Real.log (lam N) ≤ lam N :=
      (Real.log_le_log hlam_pos hlam_le_exp).trans (Real.log_exp (lam N)).le
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans
        (Real.log_exp 1).le
    have hB : |Real.log C₀⁻¹| + (l + 2) + 1 ≤ B := le_max_right _ _
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) hN_le
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul two_ne_zero hN_pos.ne'
      _ ≤ 1 + (Real.log (lam N) - Real.log C₀ + (l + 1) * lam N) := by linarith
      _ ≤ 1 + (lam N + |Real.log C₀⁻¹| + (l + 1) * lam N) := by
          linarith [le_abs_self (Real.log C₀⁻¹), Real.log_inv C₀]
      _ ≤ B * lam N := by nlinarith [hlam_ge1, hB, abs_nonneg (Real.log C₀⁻¹)]
  exact (limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨max N₀ 1, hbound⟩)).trans_lt
    (EReal.coe_lt_top B)

/-- Maestre's characterization of $(BC)$ (Eq. (28), `main.tex:724–726`):
$\exists p \ge 1,\ \exists c > 0,\ \forall n,\ c \le e^{p \lambda_{n+1}} - e^{p \lambda_n}$. -/
def SatisfiesMaestreCondition (lam : ℕ → ℝ) : Prop :=
  ∃ p : ℝ, 1 ≤ p ∧ ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, c ≤ Real.exp (p * lam (n + 1)) - Real.exp (p * lam n)

/-- **Maestre's equivalence (`main.tex:725–727`)**: a frequency $\lambda$ satisfies Bohr's gap
condition $(BC)$ if and only if it satisfies `SatisfiesMaestreCondition lam`. -/
theorem satisfiesBohrCondition_iff_maestre {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    SatisfiesBohrCondition lam ↔ SatisfiesMaestreCondition lam := by
  constructor
  · rintro ⟨l, hl0, hbc⟩
    obtain ⟨C, hC0, hgap⟩ := hbc 1 zero_lt_one
    let p : ℝ := max 1 (l + 1)
    have hp_ge1 : 1 ≤ p := le_max_left 1 (l + 1)
    have hp_ge : l + 1 ≤ p := le_max_right 1 (l + 1)
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge1
    refine ⟨p, hp_ge1, p * C, mul_pos hp_pos hC0, fun n ↦ ?_⟩
    have hmvt : Real.exp (p * lam n) * (p * (lam (n + 1) - lam n)) ≤
        Real.exp (p * lam (n + 1)) - Real.exp (p * lam n) := by
      have hderiv : ∀ x ∈ Set.uIcc (p * lam n) (p * lam (n + 1)),
          HasDerivAt Real.exp (Real.exp x) x := fun x _ ↦ Real.hasDerivAt_exp x
      have hle : p * lam n ≤ p * lam (n + 1) :=
        mul_le_mul_of_nonneg_left (hlam.strictMono (Nat.lt_succ_self n)).le hp_pos.le
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable Real.continuous_exp _ _)
      have hmono : ∫ _ in (p * lam n)..(p * lam (n + 1)), Real.exp (p * lam n) ≤
          ∫ x in (p * lam n)..(p * lam (n + 1)), Real.exp x :=
        intervalIntegral.integral_mono_on hle (Continuous.intervalIntegrable continuous_const _ _)
          (Continuous.intervalIntegrable Real.continuous_exp _ _)
          fun x hx ↦ Real.exp_le_exp.mpr hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono
      linarith
    have h1 : C ≤ Real.exp (p * lam n) * (lam (n + 1) - lam n) := by
      have hgp := hgap n
      have hexp : Real.exp ((l + 1) * lam n) ≤ Real.exp (p * lam n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp_ge (hlam.nonneg n))
      calc C = Real.exp ((l + 1) * lam n) * (C * Real.exp (-(l + 1) * lam n)) := by
            rw [mul_left_comm, ← Real.exp_add]
            have : (l + 1) * lam n + -(l + 1) * lam n = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
        _ ≤ Real.exp ((l + 1) * lam n) * (lam (n + 1) - lam n) :=
            mul_le_mul_of_nonneg_left hgp (Real.exp_pos _).le
        _ ≤ Real.exp (p * lam n) * (lam (n + 1) - lam n) :=
            mul_le_mul_of_nonneg_right hexp
              (sub_nonneg.mpr (hlam.strictMono (Nat.lt_succ_self n)).le)
    calc p * C ≤ p * (Real.exp (p * lam n) * (lam (n + 1) - lam n)) :=
          mul_le_mul_of_nonneg_left h1 hp_pos.le
      _ = Real.exp (p * lam n) * (p * (lam (n + 1) - lam n)) := by ring
      _ ≤ Real.exp (p * lam (n + 1)) - Real.exp (p * lam n) := hmvt
  · rintro ⟨p, hp1, c, hc0, hma⟩
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    refine ⟨p, hp_pos, fun δ hδ ↦ ?_⟩
    have hexp_inv_pos : 0 < Real.exp (-p) := Real.exp_pos (-p)
    let C : ℝ := min (c / p) 1 * Real.exp (-p)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun n ↦ ?_⟩
    by_cases hgap1 : 1 ≤ lam (n + 1) - lam n
    · have hexp_le1 : Real.exp (-(p + δ) * lam n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
      have hC_le1 : C ≤ 1 := by
        dsimp [C]
        calc min (c / p) 1 * Real.exp (-p) ≤ 1 * Real.exp (-p) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hexp_inv_pos.le
          _ = Real.exp (-p) := one_mul _
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc C * Real.exp (-(p + δ) * lam n) ≤ 1 * 1 :=
            mul_le_mul hC_le1 hexp_le1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
        _ ≤ lam (n + 1) - lam n := hgap1
    · push Not at hgap1
      have hderiv : ∀ x ∈ Set.uIcc (p * lam n) (p * lam (n + 1)),
          HasDerivAt Real.exp (Real.exp x) x := fun x _ ↦ Real.hasDerivAt_exp x
      have hle : p * lam n ≤ p * lam (n + 1) :=
        mul_le_mul_of_nonneg_left (hlam.strictMono (Nat.lt_succ_self n)).le hp_pos.le
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable Real.continuous_exp _ _)
      have hmvt : Real.exp (p * lam (n + 1)) - Real.exp (p * lam n) ≤
          Real.exp (p * lam (n + 1)) * (p * (lam (n + 1) - lam n)) := by
        have hmono : ∫ x in (p * lam n)..(p * lam (n + 1)), Real.exp x ≤
            ∫ _ in (p * lam n)..(p * lam (n + 1)), Real.exp (p * lam (n + 1)) :=
          intervalIntegral.integral_mono_on hle
            (Continuous.intervalIntegrable Real.continuous_exp _ _)
            (Continuous.intervalIntegrable continuous_const _ _)
            fun x hx ↦ Real.exp_le_exp.mpr hx.2
        rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono
        linarith
      have h_upper : Real.exp (p * lam (n + 1)) ≤ Real.exp p * Real.exp (p * lam n) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hgap1, hp_pos])
      have hsub_nn : 0 ≤ lam (n + 1) - lam n :=
        sub_nonneg.mpr (hlam.strictMono (Nat.lt_succ_self n)).le
      have h_step : c ≤ p * Real.exp p * Real.exp (p * lam n) * (lam (n + 1) - lam n) := by
        calc c ≤ Real.exp (p * lam (n + 1)) - Real.exp (p * lam n) := hma n
          _ ≤ Real.exp (p * lam (n + 1)) * (p * (lam (n + 1) - lam n)) := hmvt
          _ ≤ (Real.exp p * Real.exp (p * lam n)) * (p * (lam (n + 1) - lam n)) :=
              mul_le_mul_of_nonneg_right h_upper (by positivity)
          _ = p * Real.exp p * Real.exp (p * lam n) * (lam (n + 1) - lam n) := by ring
      have hdiv : (c / p) * Real.exp (-p) * Real.exp (-p * lam n) ≤ lam (n + 1) - lam n := by
        have he_neg : -p * lam n = -(p * lam n) := by ring
        rw [Real.exp_neg, he_neg, Real.exp_neg]
        have h1 : c ≤ p * Real.exp p * Real.exp (p * lam n) * (lam (n + 1) - lam n) := h_step
        have hpos_den : 0 < p * Real.exp p * Real.exp (p * lam n) := by positivity
        calc (c / p) * (Real.exp p)⁻¹ * (Real.exp (p * lam n))⁻¹
            = c / (p * Real.exp p * Real.exp (p * lam n)) := by field_simp [hp_pos.ne']
          _ ≤ (p * Real.exp p * Real.exp (p * lam n) * (lam (n + 1) - lam n)) /
                (p * Real.exp p * Real.exp (p * lam n)) :=
              div_le_div_of_nonneg_right h1 hpos_den.le
          _ = lam (n + 1) - lam n := mul_div_cancel_left₀ _ hpos_den.ne'
      have hexp_mon : Real.exp (-(p + δ) * lam n) ≤ Real.exp (-p * lam n) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg n])
      calc C * Real.exp (-(p + δ) * lam n)
          ≤ ((c / p) * Real.exp (-p)) * Real.exp (-p * lam n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) hexp_inv_pos.le)
              hexp_mon (Real.exp_pos _).le (by positivity)
        _ ≤ lam (n + 1) - lam n := hdiv

/-! ### Theorem 4.2 and Corollary 4.3 (`main.tex:599–623`) -/

private lemma gamma_add_one_le_two {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    Real.Gamma (k + 1) ≤ 2 := by
  have hg1 := Real.Gamma_eq_integral (by linarith : (0 : ℝ) < k + 1)
  have hg0 := Real.Gamma_eq_integral (zero_lt_one : (0 : ℝ) < 1)
  have hg2 := Real.Gamma_eq_integral (zero_lt_two : (0 : ℝ) < 2)
  rw [Real.Gamma_one] at hg0
  have hg2_val : Real.Gamma 2 = 1 := by simp
  rw [hg2_val] at hg2
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Ioi 0) volume := by
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg0; norm_num at hg0
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) volume := by
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg2; norm_num at hg2
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have hg0' : (1 : ℝ) = ∫ x in Ioi 0, Real.exp (-x) := by simpa using hg0
  have hg2' : (1 : ℝ) = ∫ x in Ioi 0, Real.exp (-x) * x := by simpa [h21] using hg2
  calc Real.Gamma (k + 1)
      = ∫ x in Ioi 0, Real.exp (-x) * x ^ (k + 1 - 1) := hg1
    _ ≤ ∫ x in Ioi 0, (Real.exp (-x) + Real.exp (-x) * x) := by
        refine setIntegral_mono_on (by
          by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg1
          exact (Real.Gamma_pos_of_pos (by linarith)).ne' hg1)
          ((hint0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).add
            (hint2.congr_fun (fun t _ ↦ by simp [h21]) measurableSet_Ioi))
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht.out
        have hk_sub : k + 1 - 1 = k := by ring
        rw [hk_sub]
        have hrpow_le : t ^ k ≤ 1 + t := by
          rcases le_or_gt t 1 with ht1 | ht1
          · linarith [Real.rpow_le_one ht_pos.le ht1 hk0.le]
          · have := Real.rpow_le_rpow_of_exponent_le ht1.le hk1
            rw [Real.rpow_one] at this; linarith
        calc Real.exp (-t) * t ^ k ≤ Real.exp (-t) * (1 + t) :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
          _ = Real.exp (-t) + Real.exp (-t) * t := by ring
    _ = (∫ x in Ioi 0, Real.exp (-x)) + ∫ x in Ioi 0, Real.exp (-x) * x :=
        integral_add (hint0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
          (hint2.congr_fun (fun t _ ↦ by simp [h21]) measurableSet_Ioi)
    _ = 1 + 1 := by rw [← hg0', ← hg2']
    _ = 2 := one_add_one_eq_two

/-- **Theorem 4.2, Part 1 (`main.tex:599–603`)**: if $\lambda$ satisfies
Landau's condition $(LC)$, then for every $\delta > 0$ there is $C = C(\delta, \lambda) > 0$ such
that for all $D \in \mathcal{D}_\infty^{ext}(\lambda)$ and all $N \in \mathbb{N}$,
$$\|S_N(D)\|_\infty \le C e^{\delta \lambda_N} \|D\|_\infty.$$ -/
theorem norm_partialSumOp_le_exp_of_landau {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hLC : SatisfiesLandauCondition lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : DInftyExt lam) (N : ℕ),
      (partialSumOp hlam N D).norm ≤ C * Real.exp (δ * lam N) * D.norm := by
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  obtain ⟨C₀, hC₀, hgap⟩ := hLC δ' hδ'
  let C : ℝ := 3 * (Real.exp 1 * 2 / Real.pi) * 2 *
    Real.exp (δ'⁻¹) * max 1 C₀⁻¹ * Real.exp 1
  have hC_pos : 0 < C := by have := Real.pi_pos; positivity
  refine ⟨C, hC_pos, fun D N ↦ ?_⟩
  let k : ℝ := Real.exp (-δ * lam N)
  have hk0 : 0 < k := Real.exp_pos _
  have hk1 : k ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg N])
  have hbnd := norm_partialSumOp_le_min_gap hlam D N hk0 hk1
  have hgam_le2 : Real.Gamma (k + 1) ≤ 2 := gamma_add_one_le_two hk0 hk1
  have h1 : (lam N + 1) ^ k ≤ Real.exp (δ'⁻¹) := by
    have hlog_le : lam N + 1 ≤ Real.exp (lam N) := by linarith [Real.add_one_le_exp (lam N)]
    have hpow1 : (lam N + 1) ^ k ≤ Real.exp (lam N) ^ k :=
      Real.rpow_le_rpow (by linarith [hlam.nonneg N]) hlog_le hk0.le
    rw [← Real.exp_mul] at hpow1
    have hexp_prod : lam N * k ≤ δ'⁻¹ := by
      have h_lin : δ' * lam N ≤ Real.exp (δ' * lam N) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have h_exp_prod : Real.exp (-δ * lam N) * Real.exp (δ' * lam N) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by dsimp [δ']; nlinarith [hlam.nonneg N])
      have h_step : δ' * (lam N * k) ≤ 1 := by
        calc δ' * (lam N * k) = (δ' * lam N) * Real.exp (-δ * lam N) := by dsimp [k]; ring
          _ ≤ Real.exp (δ' * lam N) * Real.exp (-δ * lam N) :=
              mul_le_mul_of_nonneg_right h_lin (Real.exp_pos _).le
          _ ≤ 1 := by linarith
      rw [← one_div]
      exact (le_div_iff₀' hδ').mpr (by linarith)
    exact hpow1.trans (Real.exp_le_exp.mpr hexp_prod)
  have hgap_pos : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hmin_pos : 0 < min 1 (lam (N + 1) - lam N) := lt_min zero_lt_one hgap_pos
  have h2 : (min 1 (lam (N + 1) - lam N))⁻¹ ^ k ≤ max 1 C₀⁻¹ * Real.exp 1 := by
    have h_inv_le : (min 1 (lam (N + 1) - lam N))⁻¹ ≤
        max 1 C₀⁻¹ * Real.exp (Real.exp (δ' * lam N)) := by
      rcases le_or_gt 1 (lam (N + 1) - lam N) with hge1 | hlt1
      · rw [min_eq_left hge1, inv_one]
        have : 1 ≤ Real.exp (Real.exp (δ' * lam N)) := Real.one_le_exp (Real.exp_pos _).le
        nlinarith [le_max_left (1 : ℝ) C₀⁻¹]
      · rw [min_eq_right hlt1.le]
        have hgapN := hgap N
        have h_inv_gap : (lam (N + 1) - lam N)⁻¹ ≤ C₀⁻¹ * Real.exp (Real.exp (δ' * lam N)) := by
          rw [inv_le_comm₀ hgap_pos (by positivity)]
          have h_eq : (C₀⁻¹ * Real.exp (Real.exp (δ' * lam N)))⁻¹ =
              C₀ * Real.exp (-Real.exp (δ' * lam N)) := by
            rw [mul_inv, inv_inv, Real.exp_neg]
          rw [h_eq]; exact hgapN
        exact h_inv_gap.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    calc (min 1 (lam (N + 1) - lam N))⁻¹ ^ k
        ≤ (max 1 C₀⁻¹ * Real.exp (Real.exp (δ' * lam N))) ^ k :=
          Real.rpow_le_rpow (by positivity) h_inv_le hk0.le
      _ = (max 1 C₀⁻¹) ^ k * (Real.exp (Real.exp (δ' * lam N))) ^ k :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ ≤ max 1 C₀⁻¹ * Real.exp 1 := by
          have ha : (max 1 C₀⁻¹) ^ k ≤ max 1 C₀⁻¹ :=
            Real.rpow_le_self_of_one_le (le_max_left _ _) hk1
          have hb : (Real.exp (Real.exp (δ' * lam N))) ^ k ≤ Real.exp 1 := by
            rw [← Real.exp_mul]
            refine Real.exp_le_exp.mpr ?_
            have : Real.exp (δ' * lam N) * k = Real.exp (-δ' * lam N) := by
              dsimp [k, δ']; rw [← Real.exp_add]; congr 1; ring
            rw [this]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg N])
          exact mul_le_mul ha hb (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
  have hdiv_rpow : ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k =
      (lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith [hlam.nonneg N]) (by positivity)]
  have hkinv : k⁻¹ = Real.exp (δ * lam N) := by
    dsimp [k]; rw [← Real.exp_neg]; congr 1; ring
  have hcoef : 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
      ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k ≤ C * Real.exp (δ * lam N) := by
    rw [hdiv_rpow]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlamN_nn : 0 ≤ lam N := hlam.nonneg N
    have h_step1 : (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) ≤
        (Real.exp 1 * 2 / Real.pi) * 2 * Real.exp (δ * lam N) := by
      have ha : Real.exp 1 * (k + 1) / Real.pi ≤ Real.exp 1 * 2 / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
          hpi.le
      have hb : Real.Gamma (k + 1) / k ≤ 2 * Real.exp (δ * lam N) := by
        rw [div_eq_mul_inv, hkinv]
        exact mul_le_mul_of_nonneg_right hgam_le2 (Real.exp_pos _).le
      calc (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)
          ≤ (Real.exp 1 * 2 / Real.pi) * (2 * Real.exp (δ * lam N)) :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (Real.exp 1 * 2 / Real.pi) * 2 * Real.exp (δ * lam N) := by ring
    calc 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k)
        ≤ 3 * ((Real.exp 1 * 2 / Real.pi) * 2 * Real.exp (δ * lam N)) *
            (Real.exp (δ'⁻¹) * (max 1 C₀⁻¹ * Real.exp 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_step1 zero_le_three)
            (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = C * Real.exp (δ * lam N) := by dsimp [C]; ring
  calc (partialSumOp hlam N D).norm
      ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k * D.norm := hbnd
    _ ≤ (C * Real.exp (δ * lam N)) * D.norm :=
        mul_le_mul_of_nonneg_right hcoef D.norm_nonneg
    _ = C * Real.exp (δ * lam N) * D.norm := by ring

/-- **Theorem 4.2, Part 2 (`main.tex:604`)**: every frequency satisfying
Landau's condition $(LC)$ satisfies Bohr's theorem. -/
theorem hasBohrProperty_of_satisfiesLandauCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hLC : SatisfiesLandauCondition lam) : HasBohrProperty lam := by
  refine hasBohrProperty_of_limsup_partialSumOp_le_zero hlam fun D ↦ ?_
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨δ, hδ_pos_e, hδ_lt_r⟩ := EReal.exists_between_coe_real hr
  have hδ : 0 < δ := EReal.coe_pos.mp hδ_pos_e
  obtain ⟨C, hC_pos, hLC_bnd⟩ := norm_partialSumOp_le_exp_of_landau hlam hLC (half_pos hδ)
  by_cases hD0 : D.norm = 0
  · refine (limsup_le_of_le (h := ?_)).trans hδ_lt_r.le
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hlam_pos : 0 < lam N := hlam.pos_of_pos hN
    have hS0 : (partialSumOp hlam N D).norm = 0 := by
      have := hLC_bnd D N
      rw [hD0, mul_zero] at this
      exact le_antisymm this (partialSumOp hlam N D).norm_nonneg
    simp only [not_le.mpr hlam_pos, ↓reduceIte, hS0, Real.log_zero, zero_div]
    exact EReal.coe_le_coe_iff.mpr hδ.le
  · have hD_pos : 0 < D.norm := lt_of_le_of_ne D.norm_nonneg (Ne.symm hD0)
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop
      ((|Real.log (C * D.norm)| + 1) / (δ / 2) + 1)
    have hev : ∀ N ≥ max N₀ 1,
        (if lam N ≤ 0 then (⊥ : EReal)
          else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) ≤
        ((δ : ℝ) : EReal) := by
      intro N hN
      have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
      have hlam_pos : 0 < lam N := hlam.pos_of_pos hN1
      simp only [not_le.mpr hlam_pos, ↓reduceIte]
      refine EReal.coe_le_coe_iff.mpr ?_
      rcases le_or_gt ((partialSumOp hlam N D).norm) 0 with hS_le | hS_pos
      · have hS0 : (partialSumOp hlam N D).norm = 0 :=
          le_antisymm hS_le (partialSumOp hlam N D).norm_nonneg
        rw [hS0, Real.log_zero, zero_div]; exact hδ.le
      · rw [div_le_iff₀ hlam_pos]
        have h1 : (partialSumOp hlam N D).norm ≤ (C * D.norm) * Real.exp ((δ / 2) * lam N) := by
          linarith [hLC_bnd D N]
        have hlog := Real.log_le_log hS_pos h1
        rw [Real.log_mul (mul_pos hC_pos hD_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hlam_big := hN₀ N ((le_max_left N₀ 1).trans hN)
        have h_half : |Real.log (C * D.norm)| + 1 ≤ (δ / 2) * lam N := by
          have : (|Real.log (C * D.norm)| + 1) / (δ / 2) ≤ lam N := by linarith
          have h2 := (div_le_iff₀ (half_pos hδ)).mp this
          linarith
        linarith [le_abs_self (Real.log (C * D.norm))]
    exact (limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨max N₀ 1, hev⟩)).trans hδ_lt_r.le

/-- **Corollary 4.3 (`main.tex:613–617`)**: if $\lambda$ satisfies Landau's condition
$(LC)$, then for every $\sigma > 0$ there is $C_1 = C_1(\sigma, \lambda) > 0$ such that for all
$N \in \mathbb{N}$, all $D \in \mathcal{D}_\infty^{ext}(\lambda)$, and all $s \in [\mathrm{Re} >
\sigma]$,
$$\left|\sum_{n=0}^N a_n e^{-\lambda_n s}\right| \le C_1 \|D\|_\infty.$$ -/
theorem norm_partialSum_le_on_shiftedRightHalfPlane_of_landau {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hLC : SatisfiesLandauCondition lam) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (D : DInftyExt lam) (N : ℕ) {s : ℂ},
      s ∈ shiftedRightHalfPlane σ → ‖partialSum lam D.1 N s‖ ≤ C₁ * D.norm := by
  obtain ⟨C, hC_pos, hLC_bnd⟩ := norm_partialSumOp_le_exp_of_landau hlam hLC (half_pos hσ)
  refine ⟨3 * C, by positivity, fun D N s hs ↦ ?_⟩
  rw [mem_shiftedRightHalfPlane] at hs
  let s₀ : ℂ := (s.im : ℝ) * Complex.I
  let z : ℂ := (s.re : ℝ)
  have hsum_sz : s₀ + z = s := by apply Complex.ext <;> simp [s₀, z]
  have hD_nn : 0 ≤ D.norm := D.norm_nonneg
  have hline : ∀ (M : ℕ) (τ : ℝ),
      ‖partialSum lam D.1 M ((τ : ℝ) * Complex.I)‖ ≤ C * Real.exp ((σ / 2) * lam M) * D.norm := by
    intro M τ
    have hd : Differentiable ℂ (partialSum lam D.1 M) := fun w ↦
      (differentiableOn_partialSum lam D.1 M Set.univ w trivial).differentiableAt Filter.univ_mem
    have hcont : Continuous (fun ε : ℝ ↦
        ‖partialSum lam D.1 M ((ε : ℂ) + (τ : ℝ) * Complex.I)‖) :=
      (hd.continuous.comp (Complex.continuous_ofReal.add continuous_const)).norm
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ‖partialSum lam D.1 M ((ε : ℂ) + (τ : ℝ) * Complex.I)‖ ≤
          C * Real.exp ((σ / 2) * lam M) * D.norm := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε ↦ ?_)
      have hw : ((ε : ℂ) + (τ : ℝ) * Complex.I) ∈ rightHalfPlane := by
        simpa [mem_rightHalfPlane] using hε
      rw [← partialSumOp_extFun_eqOn hlam M D hw]
      exact (partialSumOp hlam M D).norm_extFun_apply_le hw |>.trans (hLC_bnd D M)
    exact le_of_tendsto (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds) hev
  rw [← hsum_sz, partialSum_abel_shift]
  have hterm1 : ‖partialSum lam D.1 N s₀ * Complex.exp (-(lam N : ℂ) * z)‖ ≤ C * D.norm := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(lam N : ℂ) * z).re = -lam N * s.re := by simp [z]
    rw [hre]
    have h1 := hline N s.im
    have h2 : Real.exp ((σ / 2) * lam N) * Real.exp (-lam N * s.re) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg N])
    calc ‖partialSum lam D.1 N s₀‖ * Real.exp (-lam N * s.re)
        ≤ (C * Real.exp ((σ / 2) * lam N) * D.norm) * Real.exp (-lam N * s.re) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C * D.norm * (Real.exp ((σ / 2) * lam N) * Real.exp (-lam N * s.re)) := by ring
      _ ≤ C * D.norm * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * D.norm := mul_one _
  have hsum_bnd : ‖∑ n ∈ Finset.range N, partialSum lam D.1 n s₀ *
        (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖ ≤
      2 * C * D.norm := by
    let α : ℝ := s.re - σ / 2
    have hα : 0 < α := by dsimp [α]; linarith
    have h_ratio : s.re / α ≤ 2 := by rw [div_le_iff₀ hα]; dsimp [α]; linarith
    have h_each : ∀ n ∈ Finset.range N,
        ‖partialSum lam D.1 n s₀ *
          (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖ ≤
        2 * C * D.norm * (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1))) := by
      intro n _
      rw [norm_mul]
      have hsub_z : Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z) =
          ((Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re) : ℝ) : ℂ) := by
        simp [z]
      have hmono : Real.exp (-lam (n + 1) * s.re) ≤ Real.exp (-lam n * s.re) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam.strictMono (Nat.lt_succ_self n)])
      rw [hsub_z, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hmono)]
      have h_ibp : Real.exp ((σ / 2) * lam n) *
          (Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re)) ≤
          2 * (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1))) := by
        have h_int1 : Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re) =
            s.re * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-s.re * t) := by
          rw [integral_real_exp_mul_sub (neg_ne_zero.mpr (by linarith))]
          field_simp [show s.re ≠ 0 by linarith]; ring
        have h_int2 : Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1)) =
            α * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t) := by
          rw [integral_real_exp_mul_sub (neg_ne_zero.mpr hα.ne')]
          field_simp [hα.ne']; ring
        have h_int_le : Real.exp ((σ / 2) * lam n) *
            ∫ t in (lam n)..(lam (n + 1)), Real.exp (-s.re * t) ≤
            ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on
            (hlam.strictMono (Nat.lt_succ_self n)).le
            ((by fun_prop : Continuous fun t : ℝ ↦
              Real.exp ((σ / 2) * lam n) * Real.exp (-s.re * t)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t)).intervalIntegrable _ _)
            fun t ht ↦ ?_
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by dsimp [α]; nlinarith [ht.1])
        rw [h_int1, h_int2]
        have h_nonneg : 0 ≤ ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t) :=
          intervalIntegral.integral_nonneg (hlam.strictMono (Nat.lt_succ_self n)).le
            fun _ _ ↦ (Real.exp_pos _).le
        calc Real.exp ((σ / 2) * lam n) *
              (s.re * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-s.re * t))
            = s.re * (Real.exp ((σ / 2) * lam n) *
                ∫ t in (lam n)..(lam (n + 1)), Real.exp (-s.re * t)) := by ring
          _ ≤ s.re * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_left h_int_le (by linarith)
          _ ≤ (2 * α) * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp h_ratio) h_nonneg
          _ = 2 * (α * ∫ t in (lam n)..(lam (n + 1)), Real.exp (-α * t)) := by ring
      calc ‖partialSum lam D.1 n s₀‖ *
            (Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re))
          ≤ (C * Real.exp ((σ / 2) * lam n) * D.norm) *
              (Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re)) :=
            mul_le_mul_of_nonneg_right (hline n s.im) (sub_nonneg.mpr hmono)
        _ = C * D.norm * (Real.exp ((σ / 2) * lam n) *
              (Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re))) := by ring
        _ ≤ C * D.norm * (2 * (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1)))) :=
            mul_le_mul_of_nonneg_left h_ibp (by positivity)
        _ = 2 * C * D.norm * (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1))) := by ring
    have h_tele : ∑ n ∈ Finset.range N, (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1))) =
        Real.exp (-α * lam 0) - Real.exp (-α * lam N) :=
      Finset.sum_range_sub' (fun n ↦ Real.exp (-α * lam n)) N
    calc ‖∑ n ∈ Finset.range N, partialSum lam D.1 n s₀ *
            (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖
        ≤ ∑ n ∈ Finset.range N, ‖partialSum lam D.1 n s₀ *
            (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N,
            2 * C * D.norm * (Real.exp (-α * lam n) - Real.exp (-α * lam (n + 1))) :=
          Finset.sum_le_sum h_each
      _ = 2 * C * D.norm * (Real.exp (-α * lam 0) - Real.exp (-α * lam N)) := by
          rw [← Finset.mul_sum, h_tele]
      _ ≤ 2 * C * D.norm * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : Real.exp (-α * lam 0) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg 0])
          linarith [Real.exp_pos (-α * lam N)]
      _ = 2 * C * D.norm := mul_one _
  calc ‖partialSum lam D.1 N s₀ * Complex.exp (-(lam N : ℂ) * z) +
          ∑ n ∈ Finset.range N, partialSum lam D.1 n s₀ *
            (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖
      ≤ ‖partialSum lam D.1 N s₀ * Complex.exp (-(lam N : ℂ) * z)‖ +
          ‖∑ n ∈ Finset.range N, partialSum lam D.1 n s₀ *
            (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖ :=
        norm_add_le _ _
    _ ≤ C * D.norm + 2 * C * D.norm := add_le_add hterm1 hsum_bnd
    _ = 3 * C * D.norm := by ring

/-! ### Theorem 4.4 (`main.tex:626–630`) and Theorem 4.6 (`main.tex:644–648`) -/

/-- **Theorem 4.4 (`main.tex:626–630`)**: if $\lambda$ satisfies Bohr's gap condition
$(BC)$, then there is a constant $C = C(\lambda) > 0$ such that for all
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ and all $N \ge 1$ (so $\lambda_N > 0$),
$$\|S_N(D)\|_\infty \le C \lambda_N \|D\|_\infty.$$ -/
theorem norm_partialSumOp_le_mul_of_bohr {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hBC : SatisfiesBohrCondition lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : DInftyExt lam) {N : ℕ}, 1 ≤ N →
      (partialSumOp hlam N D).norm ≤ C * lam N * D.norm := by
  obtain ⟨l, _, hBC'⟩ := hBC
  obtain ⟨C₀, hC₀, hgap⟩ := hBC' 1 zero_lt_one
  have hlam1_pos : 0 < lam 1 := hlam.pos_of_pos zero_lt_one
  let C : ℝ := 3 * (Real.exp 1 * 2 / Real.pi) * 2 *
    Real.exp 1 * max 1 C₀⁻¹ * Real.exp (l + 1) * (1 + (lam 1)⁻¹)
  have hC_pos : 0 < C := by have := Real.pi_pos; positivity
  refine ⟨C, hC_pos, fun D N hN ↦ ?_⟩
  have hlamN_pos : 0 < lam N := hlam.pos_of_pos hN
  let k : ℝ := (lam N + 1)⁻¹
  have hk0 : 0 < k := inv_pos.mpr (by linarith)
  have hk1 : k ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have hbnd := norm_partialSumOp_le_min_gap hlam D N hk0 hk1
  have hgam := gamma_add_one_le_two hk0 hk1
  have h1 : (lam N + 1) ^ k ≤ Real.exp 1 := by
    have hlog : lam N + 1 ≤ Real.exp (lam N + 1) := by linarith [Real.add_one_le_exp (lam N + 1)]
    calc (lam N + 1) ^ k ≤ Real.exp (lam N + 1) ^ k :=
          Real.rpow_le_rpow (by linarith) hlog hk0.le
      _ = Real.exp ((lam N + 1) * k) := (Real.exp_mul _ _).symm
      _ = Real.exp 1 := by dsimp [k]; rw [mul_inv_cancel₀ (by linarith)]
  have hgap_pos : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hmin_pos : 0 < min 1 (lam (N + 1) - lam N) := lt_min zero_lt_one hgap_pos
  have h2 : (min 1 (lam (N + 1) - lam N))⁻¹ ^ k ≤ max 1 C₀⁻¹ * Real.exp (l + 1) := by
    have h_inv_le : (min 1 (lam (N + 1) - lam N))⁻¹ ≤
        max 1 C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1)) := by
      rcases le_or_gt 1 (lam (N + 1) - lam N) with hge1 | hlt1
      · rw [min_eq_left hge1, inv_one]
        have : 1 ≤ Real.exp ((l + 1) * (lam N + 1)) := Real.one_le_exp (by positivity)
        nlinarith [le_max_left (1 : ℝ) C₀⁻¹]
      · rw [min_eq_right hlt1.le]
        have h_inv_gap : (lam (N + 1) - lam N)⁻¹ ≤
            C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1)) := by
          rw [inv_le_comm₀ hgap_pos (by positivity)]
          have h_eq : (C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1)))⁻¹ =
              C₀ * Real.exp (-(l + 1) * (lam N + 1)) := by
            have he : -(l + 1) * (lam N + 1) = -((l + 1) * (lam N + 1)) := by ring
            rw [mul_inv, inv_inv, he, Real.exp_neg]
          rw [h_eq]
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀.le).trans
            (hgap N)
        exact h_inv_gap.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    calc (min 1 (lam (N + 1) - lam N))⁻¹ ^ k
        ≤ (max 1 C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1))) ^ k :=
          Real.rpow_le_rpow (by positivity) h_inv_le hk0.le
      _ = (max 1 C₀⁻¹) ^ k * (Real.exp ((l + 1) * (lam N + 1))) ^ k :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ ≤ max 1 C₀⁻¹ * Real.exp (l + 1) := by
          have ha : (max 1 C₀⁻¹) ^ k ≤ max 1 C₀⁻¹ :=
            Real.rpow_le_self_of_one_le (le_max_left _ _) hk1
          have hb : (Real.exp ((l + 1) * (lam N + 1))) ^ k = Real.exp (l + 1) := by
            rw [← Real.exp_mul]; dsimp [k]
            congr 1; field_simp [show lam N + 1 ≠ 0 by linarith]
          rw [hb]
          exact mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
  have hdiv_rpow : ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k =
      (lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity)]
  have hlam_add1 : lam N + 1 ≤ (1 + (lam 1)⁻¹) * lam N := by
    have hlam1_le : lam 1 ≤ lam N := hlam.strictMono.monotone hN
    have h1_le : 1 ≤ (lam 1)⁻¹ * lam N := by
      rw [inv_mul_eq_div, one_le_div hlam1_pos]; exact hlam1_le
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoef : 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
      ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k ≤ C * lam N := by
    rw [hdiv_rpow]
    have ha : Real.exp 1 * (k + 1) / Real.pi ≤ Real.exp 1 * 2 / Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
        hpi.le
    have hb : Real.Gamma (k + 1) / k ≤ 2 * (lam N + 1) := by
      rw [div_eq_mul_inv, show k⁻¹ = lam N + 1 by dsimp [k]; exact inv_inv _]
      exact mul_le_mul_of_nonneg_right hgam (by linarith)
    calc 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k)
        ≤ 3 * ((Real.exp 1 * 2 / Real.pi) * (2 * ((1 + (lam 1)⁻¹) * lam N))) *
            (Real.exp 1 * (max 1 C₀⁻¹ * Real.exp (l + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul ha (hb.trans (mul_le_mul_of_nonneg_left hlam_add1 zero_le_two))
              (by positivity) (by positivity)) zero_le_three)
            (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = C * lam N := by dsimp [C]; ring
  calc (partialSumOp hlam N D).norm
      ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k * D.norm := hbnd
    _ ≤ (C * lam N) * D.norm := mul_le_mul_of_nonneg_right hcoef D.norm_nonneg
    _ = C * lam N * D.norm := by ring

/-- **Theorem 4.6 (Eq. (26), `main.tex:644–648`)**: if $\lambda$ satisfies the
polynomial-exponent gap condition of order $d > 0$, then there is $C = C(d, \lambda) > 0$ such
that for all $D \in \mathcal{D}_\infty^{ext}(\lambda)$ and all $N \ge 1$,
$$\|S_N(D)\|_\infty \le C \lambda_N^d \|D\|_\infty.$$ -/
theorem norm_partialSumOp_le_rpow_of_polyGap {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {d : ℝ} (hd : 0 < d) (hPG : SatisfiesPolyGapCondition lam d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : DInftyExt lam) {N : ℕ}, 1 ≤ N →
      (partialSumOp hlam N D).norm ≤ C * (lam N) ^ d * D.norm := by
  obtain ⟨l, hl, hPG'⟩ := hPG
  obtain ⟨C₀, hC₀, hgap⟩ := hPG' 1 zero_lt_one
  have hlam1_pos : 0 < lam 1 := hlam.pos_of_pos zero_lt_one
  let C : ℝ := 3 * (Real.exp 1 * 2 / Real.pi) * 2 *
    Real.exp (1 + d⁻¹) * max 1 C₀⁻¹ * Real.exp ((l + 1) * (2 : ℝ) ^ d) * (1 + ((lam 1) ^ d)⁻¹)
  have hC_pos : 0 < C := by have := Real.pi_pos; positivity
  refine ⟨C, hC_pos, fun D N hN ↦ ?_⟩
  have hlamN_pos : 0 < lam N := hlam.pos_of_pos hN
  have hlamNd_pos : 0 < (lam N) ^ d := Real.rpow_pos_of_pos hlamN_pos d
  let k : ℝ := ((lam N) ^ d + 1)⁻¹
  have hk0 : 0 < k := inv_pos.mpr (by linarith)
  have hk1 : k ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have hbnd := norm_partialSumOp_le_min_gap hlam D N hk0 hk1
  have hgam := gamma_add_one_le_two hk0 hk1
  have h1 : (lam N + 1) ^ k ≤ Real.exp (1 + d⁻¹) := by
    have h_inv_rpow : lam N = ((lam N) ^ d) ^ d⁻¹ :=
      (Real.rpow_rpow_inv hlamN_pos.le hd.ne').symm
    have h_lin : (lam N) ^ d ≤ Real.exp ((lam N) ^ d) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h_lam_le : lam N ≤ Real.exp (d⁻¹ * (lam N) ^ d) := by
      calc lam N = ((lam N) ^ d) ^ d⁻¹ := h_inv_rpow
        _ ≤ (Real.exp ((lam N) ^ d)) ^ d⁻¹ :=
            Real.rpow_le_rpow hlamNd_pos.le h_lin (inv_nonneg.mpr hd.le)
        _ = Real.exp ((lam N) ^ d * d⁻¹) := (Real.exp_mul _ _).symm
        _ = Real.exp (d⁻¹ * (lam N) ^ d) := by rw [mul_comm]
    have h_add1 : lam N + 1 ≤ Real.exp (1 + d⁻¹ * (lam N) ^ d) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he_ge1 : 1 ≤ Real.exp (d⁻¹ * (lam N) ^ d) := Real.one_le_exp (by positivity)
      rw [Real.exp_add]
      nlinarith
    have h_prod_le : (1 + d⁻¹ * (lam N) ^ d) * k ≤ 1 + d⁻¹ := by
      dsimp [k]
      rw [mul_inv_le_iff₀ (by linarith)]
      have : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
      have : 0 ≤ (lam N) ^ d := hlamNd_pos.le
      nlinarith
    calc (lam N + 1) ^ k ≤ (Real.exp (1 + d⁻¹ * (lam N) ^ d)) ^ k :=
          Real.rpow_le_rpow (by linarith) h_add1 hk0.le
      _ = Real.exp ((1 + d⁻¹ * (lam N) ^ d) * k) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (1 + d⁻¹) := Real.exp_le_exp.mpr h_prod_le
  have hgap_pos : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hmin_pos : 0 < min 1 (lam (N + 1) - lam N) := lt_min zero_lt_one hgap_pos
  have h2 : (min 1 (lam (N + 1) - lam N))⁻¹ ^ k ≤
      max 1 C₀⁻¹ * Real.exp ((l + 1) * (2 : ℝ) ^ d) := by
    have h_inv_le : (min 1 (lam (N + 1) - lam N))⁻¹ ≤
        max 1 C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1) ^ d) := by
      rcases le_or_gt 1 (lam (N + 1) - lam N) with hge1 | hlt1
      · rw [min_eq_left hge1, inv_one]
        have : 1 ≤ Real.exp ((l + 1) * (lam N + 1) ^ d) := Real.one_le_exp (by positivity)
        nlinarith [le_max_left (1 : ℝ) C₀⁻¹]
      · rw [min_eq_right hlt1.le]
        have h_inv_gap : (lam (N + 1) - lam N)⁻¹ ≤
            C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1) ^ d) := by
          rw [inv_le_comm₀ hgap_pos (by positivity)]
          have h_eq : (C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1) ^ d))⁻¹ =
              C₀ * Real.exp (-(l + 1) * (lam N + 1) ^ d) := by
            have he : -(l + 1) * (lam N + 1) ^ d = -((l + 1) * (lam N + 1) ^ d) := by ring
            rw [mul_inv, inv_inv, he, Real.exp_neg]
          rw [h_eq]
          have hpow_mono : (lam N) ^ d ≤ (lam N + 1) ^ d :=
            Real.rpow_le_rpow hlamN_pos.le (by linarith) hd.le
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀.le).trans
            (hgap N)
        exact h_inv_gap.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have h_pow_bound : (lam N + 1) ^ d * k ≤ (2 : ℝ) ^ d := by
      have h_base : lam N + 1 ≤ 2 * max 1 (lam N) := by
        rcases le_or_gt 1 (lam N) with hge | hlt
        · rw [max_eq_right hge]; linarith
        · rw [max_eq_left hlt.le]; linarith
      have h_rpow : (lam N + 1) ^ d ≤ (2 : ℝ) ^ d * ((lam N) ^ d + 1) := by
        calc (lam N + 1) ^ d ≤ (2 * max 1 (lam N)) ^ d :=
              Real.rpow_le_rpow (by linarith) h_base hd.le
          _ = (2 : ℝ) ^ d * (max 1 (lam N)) ^ d := Real.mul_rpow zero_le_two (by positivity)
          _ ≤ (2 : ℝ) ^ d * ((lam N) ^ d + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_or_gt 1 (lam N) with hge | hlt
              · rw [max_eq_right hge]; linarith
              · rw [max_eq_left hlt.le, Real.one_rpow]; linarith
      dsimp [k]
      rw [mul_inv_le_iff₀ (by linarith)]
      linarith
    calc (min 1 (lam (N + 1) - lam N))⁻¹ ^ k
        ≤ (max 1 C₀⁻¹ * Real.exp ((l + 1) * (lam N + 1) ^ d)) ^ k :=
          Real.rpow_le_rpow (by positivity) h_inv_le hk0.le
      _ = (max 1 C₀⁻¹) ^ k * (Real.exp ((l + 1) * (lam N + 1) ^ d)) ^ k :=
          Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ ≤ max 1 C₀⁻¹ * Real.exp ((l + 1) * (2 : ℝ) ^ d) := by
          have ha : (max 1 C₀⁻¹) ^ k ≤ max 1 C₀⁻¹ :=
            Real.rpow_le_self_of_one_le (le_max_left _ _) hk1
          have hb : (Real.exp ((l + 1) * (lam N + 1) ^ d)) ^ k ≤
              Real.exp ((l + 1) * (2 : ℝ) ^ d) := by
            rw [← Real.exp_mul]
            refine Real.exp_le_exp.mpr ?_
            have : (l + 1) * (lam N + 1) ^ d * k = (l + 1) * ((lam N + 1) ^ d * k) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left h_pow_bound (by positivity)
          exact mul_le_mul ha hb (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
  have hdiv_rpow : ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k =
      (lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity)]
  have hlamd_add1 : (lam N) ^ d + 1 ≤ (1 + ((lam 1) ^ d)⁻¹) * (lam N) ^ d := by
    have hlam1_le : lam 1 ≤ lam N := hlam.strictMono.monotone hN
    have hlam1d_pos : 0 < (lam 1) ^ d := Real.rpow_pos_of_pos hlam1_pos d
    have hlam1d_le : (lam 1) ^ d ≤ (lam N) ^ d := Real.rpow_le_rpow hlam1_pos.le hlam1_le hd.le
    have h1_le : 1 ≤ ((lam 1) ^ d)⁻¹ * (lam N) ^ d := by
      rw [inv_mul_eq_div, one_le_div hlam1d_pos]; exact hlam1d_le
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoef : 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
      ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k ≤ C * (lam N) ^ d := by
    rw [hdiv_rpow]
    have ha : Real.exp 1 * (k + 1) / Real.pi ≤ Real.exp 1 * 2 / Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
        hpi.le
    have hb : Real.Gamma (k + 1) / k ≤ 2 * ((lam N) ^ d + 1) := by
      rw [div_eq_mul_inv, show k⁻¹ = (lam N) ^ d + 1 by dsimp [k]; exact inv_inv _]
      exact mul_le_mul_of_nonneg_right hgam (by linarith)
    calc 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) ^ k * (min 1 (lam (N + 1) - lam N))⁻¹ ^ k)
        ≤ 3 * ((Real.exp 1 * 2 / Real.pi) * (2 * ((1 + ((lam 1) ^ d)⁻¹) * (lam N) ^ d))) *
            (Real.exp (1 + d⁻¹) * (max 1 C₀⁻¹ * Real.exp ((l + 1) * (2 : ℝ) ^ d))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul ha (hb.trans (mul_le_mul_of_nonneg_left hlamd_add1 zero_le_two))
              (by positivity) (by positivity)) zero_le_three)
            (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = C * (lam N) ^ d := by dsimp [C]; ring
  calc (partialSumOp hlam N D).norm
      ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          ((lam N + 1) / min 1 (lam (N + 1) - lam N)) ^ k * D.norm := hbnd
    _ ≤ (C * (lam N) ^ d) * D.norm := mul_le_mul_of_nonneg_right hcoef D.norm_nonneg
    _ = C * (lam N) ^ d * D.norm := by ring

end Papers.arxiv_1812_04925
