module

public import Papers.arxiv_1804_08103.Convolutions
public import Papers.arxiv_1804_08103.HolomorphicDisk

/-!
# Diagonal Projection-Series Operators on Holomorphic Disks

This module formalizes the diagonal projection-series operator calculus $\mathcal{P}(\alpha)$ on the
holomorphic disk space $H_0$ (`Complex.HolomorphicDiskZero R`) from `arXiv:1804.08103v1`
(Section 4, lines 631–702): guarded unit root growth `ArithmeticFunction.HasUnitRootGrowth` in
`ℝ≥0∞` with real-`limsup`, exponential-bound, and Möbius-inversion characterizations; the three-way
`TFAE` equivalence between root growth, continuous diagonal multipliers, and compactly convergent
projection series (eq. (4.9), Proposition 4.1); the lcm-convolution homomorphism
`Complex.diagSeriesOp`
($\mathcal{P}(1) = \mathrm{id}_{H_0}$, $\mathcal{P}(\alpha \mathbin{\square} \beta) =
\mathcal{P}(\alpha)\mathcal{P}(\beta)$, $\mathcal{P}(\alpha^{\square r}) = \mathcal{P}(\alpha)^r$,
eq. (4.10)); and concrete identifications $\mathcal{P}(\varphi) = \theta$,
$\mathcal{P}(J_r) = \theta^r$, $\mathcal{P}(\mu) = e_1 \otimes e_1$, and
$\mathcal{P}(\mu * \nu_{-1}) = I U^*$ (eq. (4.13)).

## Main declarations

* `ArithmeticFunction.HasUnitRootGrowth`, `ArithmeticFunction.invId`.
* `Complex.diagSeriesOp`, `Complex.rankOneMonomialOneOp`, `Complex.hasUnitRootGrowth_tfae`.
* `Complex.diagSeriesOp_one`, `Complex.diagSeriesOp_lcmMul`, `Complex.diagSeriesOp_lcmPow`.
* `Complex.diagSeriesOp_totient`, `Complex.diagSeriesOp_jordanTotient`,
  `Complex.diagSeriesOp_moebius`, `Complex.diagSeriesOp_moebius_mul_invId`.

## Source correspondence

* `arXiv:1804.08103v1`, Section 4 (Proposition 4.1, eqs. (4.9)–(4.10), lines 631–678):
  `ArithmeticFunction.HasUnitRootGrowth`, `ArithmeticFunction.hasUnitRootGrowth_iff_real`,
  `ArithmeticFunction.hasUnitRootGrowth_iff_forall_gt_one`,
  `ArithmeticFunction.hasUnitRootGrowth_iff_self`,
  `ArithmeticFunction.not_hasUnitRootGrowth_two_pow`, `Complex.hasSum_projOp_monomialDisk_zero`,
  `Complex.hasUnitRootGrowth_iff_exists_clm`,
  `Complex.hasUnitRootGrowth_iff_summable_and_continuous`, `Complex.hasUnitRootGrowth_tfae`,
  `Complex.diagSeriesOp`, `Complex.hasSum_projOpZero_diagSeriesOp`,
  `Complex.diagSeriesOp_apply_eq_tsum`, `Complex.diagSeriesOp_monomialDiskZero`,
  `Complex.diagSeriesOp_one`, `Complex.diagSeriesOp_lcmMul`, `Complex.diagSeriesOp_lcmPow`.
* `arXiv:1804.08103v1`, Section 4 (eqs. (4.13)–(4.14), lines 680–702):
  `ArithmeticFunction.hasUnitRootGrowth_totient`, `Complex.diagSeriesOp_totient`,
  `ArithmeticFunction.hasUnitRootGrowth_jordanTotient`, `Complex.diagSeriesOp_jordanTotient`,
  `Complex.rankOneMonomialOneOp`, `ArithmeticFunction.hasUnitRootGrowth_moebius`,
  `Complex.diagSeriesOp_moebius`, `ArithmeticFunction.invId`,
  `ArithmeticFunction.hasUnitRootGrowth_moebius_mul_invId`,
  `Complex.diagSeriesOp_moebius_mul_invId`, `Complex.eulerOp_mul_integralBackwardShiftOp`,
  `Complex.integralBackwardShiftOp_mul_eulerOp`, `Complex.diagSeriesOp_moebius_mul_pow_one`,
  `Complex.eulerOp_ne_integralBackwardShiftOp`,
  `Complex.diagSeriesOp_moebius_mul_pow_one_monomialDiskZero_two_ne`.

## Formalization Notes

* **Section 4, line 662 (`arXiv:1804.08103v1`)**: Writes $\limsup_{m \to \infty} |a_m|^{1/m} \le R$
  in place of $R^{-1}$ for $\sum_{m=1}^\infty a_m z^m \in H_R$; the conclusion holds via
  $z / (R - z) = \sum_{m=1}^\infty R^{-m} z^m$ (`Complex.testGeomDiskZero`).
* **Section 4, line 701 (`arXiv:1804.08103v1`)**: Writes $\mathcal{P}(\mu * \nu_1) = I U^*$, whereas
  $\mu * \nu_1 = \varphi$ gives $\mathcal{P}(\mu * \nu_1) = \theta \ne I U^*$
  (`Complex.diagSeriesOp_moebius_mul_pow_one`, `Complex.eulerOp_ne_integralBackwardShiftOp`);
  replacing $\nu_1$ by $\nu_{-1}(n) = n^{-1}$ (`ArithmeticFunction.invId`) yields
  $\mathcal{P}(\mu * \nu_{-1}) = I U^*$ (`Complex.diagSeriesOp_moebius_mul_invId`).
-/

public section
open Filter Function Metric Set TopologicalSpace Topology PaperLib
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ENNReal NNReal Real

/-! ### 1. Unit Root-Growth Condition on `ArithmeticFunction ℂ` -/

namespace Papers.arxiv_1804_08103
open scoped Papers.arxiv_1804_08103.ArithmeticFunction.Lcm
namespace ArithmeticFunction
open _root_.ArithmeticFunction
section SequenceRootGrowthHelpers
private theorem nnnorm_rpow_one_div_le_iff {w : ℂ} {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    (‖w‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)) ≤ ENNReal.ofReal a ↔ ‖w‖ ≤ a ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := ENNReal.rpow_le_rpow h hm_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg ha.le m)).mp hp
  · have hp : (‖w‖₊ : ℝ≥0∞) ≤ (ENNReal.ofReal a) ^ (m : ℝ) := by
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal h
    exact (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one])
private theorem seq_limsup_le_one_iff_forall_gt_one {u : ℕ → ℂ} :
    limsup (fun m : ℕ ↦ (‖u m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop ≤ 1 ↔
      ∀ η : ℝ, 1 < η → ∃ C > 0, ∀ m : ℕ, 0 < m → ‖u m‖ ≤ C * η ^ m := by
  refine ⟨fun h η hη ↦ ?_, fun h ↦ ?_⟩
  · have hη0 : 0 < η := zero_lt_one.trans hη
    have hlt : limsup (fun m : ℕ ↦ (‖u m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop < ENNReal.ofReal η :=
      h.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hη0).mpr hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
    let C : ℝ := 1 + ∑ k ∈ Finset.range (max N 1), ‖u k‖ / η ^ k
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (max N 1), ‖u k‖ / η ^ k :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hη0.le k)
    refine ⟨C, by linarith, fun m hm ↦ ?_⟩; by_cases hmN : max N 1 ≤ m
    · exact ((nnnorm_rpow_one_div_le_iff hη0 hm).mp (hN m ((le_max_left N 1).trans hmN)).le).trans
        (le_mul_of_one_le_left (pow_nonneg hη0.le m) (by linarith))
    · have hmem : m ∈ Finset.range (max N 1) := Finset.mem_range.mpr (not_le.mp hmN)
      have hle : ‖u m‖ / η ^ m ≤ ∑ k ∈ Finset.range (max N 1), ‖u k‖ / η ^ k :=
        Finset.single_le_sum (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hη0.le k)) hmem
      exact (div_le_iff₀ (pow_pos hη0 m)).mp (by linarith)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    set η' : ℝ := 1 + (ε : ℝ) / 2 with hη'_def; set η : ℝ := 1 + (ε : ℝ) with hη_def
    have hη'1 : 1 < η' := by linarith
    have hη'0 : 0 < η' := by linarith
    have hη0 : 0 < η := by linarith
    have hq1 : 1 < η / η' := (one_lt_div hη'0).mpr (by linarith)
    obtain ⟨C, _, hC⟩ := h η' hη'1
    refine limsup_le_of_le isCobounded_le_of_bot ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_ge_atTop C,
      eventually_ge_atTop 1] with m hmC hm1
    have heq_ε : (1 : ℝ≥0∞) + ε = ENNReal.ofReal η := by
      rw [hη_def, ← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg ε)]
    rw [heq_ε, nnnorm_rpow_one_div_le_iff hη0 hm1]
    calc ‖u m‖ ≤ (η / η') ^ m * η' ^ m :=
          (hC m hm1).trans (mul_le_mul_of_nonneg_right hmC (pow_nonneg hη'0.le m))
      _ = η ^ m := by rw [← mul_pow, div_mul_cancel₀ _ hη'0.ne']
private theorem seq_limsup_le_one_iff_real {u : ℕ → ℂ} :
    limsup (fun m : ℕ ↦ (‖u m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop ≤ 1 ↔
      IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ ‖u m‖ ^ (1 / (m : ℝ))) ∧
        limsup (fun m : ℕ ↦ ‖u m‖ ^ (1 / (m : ℝ))) atTop ≤ 1 := by
  let f : ℕ → ℝ := fun m ↦ ‖u m‖ ^ (1 / (m : ℝ))
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h_ofReal : (fun m : ℕ ↦ (‖u m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) = fun m ↦ ENNReal.ofReal (f m) := by
    ext m; dsimp only [f]
    have hexp : 0 ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg m)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hexp, ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le atTop (.of_forall hf_nn)
  rw [h_ofReal]; refine ⟨fun h ↦ ?_, fun ⟨hbdd, hlim⟩ ↦ ?_⟩
  · have hlt2 : limsup (fun m ↦ ENNReal.ofReal (f m)) atTop < ENNReal.ofReal 2 :=
      h.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two)
    have hev2 : ∀ᶠ m : ℕ in atTop, f m ≤ 2 := (eventually_lt_of_limsup_lt hlt2).mono fun m hm ↦
      ((ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mp hm).le
    refine ⟨⟨2, eventually_map.mpr hev2⟩, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have h1ε : 0 < 1 + ε := by linarith
    have hltε : limsup (fun m ↦ ENNReal.ofReal (f m)) atTop < ENNReal.ofReal (1 + ε) :=
      h.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff h1ε).mpr (by linarith))
    exact limsup_le_of_le hcobdd ((eventually_lt_of_limsup_lt hltε).mono fun m hm ↦
      ((ENNReal.ofReal_lt_ofReal_iff h1ε).mp hm).le)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hev : ∀ᶠ m : ℕ in atTop, f m < 1 + (ε : ℝ) :=
      eventually_lt_of_limsup_lt (hlim.trans_lt (by linarith)) hbdd
    refine limsup_le_of_le isCobounded_le_of_bot (hev.mono fun m hm ↦ ?_)
    have heq : (1 : ℝ≥0∞) + ε = ENNReal.ofReal (1 + (ε : ℝ)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg ε)]
    rw [heq]; exact ENNReal.ofReal_le_ofReal hm.le
private theorem nat_cast_le_inv_sub_mul_pow {η : ℝ} (hη : 1 < η) (n : ℕ) :
    (n : ℝ) ≤ (η - 1)⁻¹ * η ^ n := by
  have hbern : 1 + (n : ℝ) * (η - 1) ≤ (1 + (η - 1)) ^ n := one_add_mul_le_pow (by linarith) n
  rw [add_sub_cancel] at hbern
  exact ((le_div_iff₀ (sub_pos.mpr hη)).mpr (by linarith)).trans_eq (div_eq_inv_mul _ _)
private theorem card_divisors_le_self {n : ℕ} (hn : 0 < n) : n.divisors.card ≤ n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  exact (Finset.card_le_card hsub).trans (by simp)
private theorem seq_limsup_mul_le_one {f g : ArithmeticFunction ℂ}
    (hf : limsup (fun n : ℕ ↦ (‖f n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ 1)
    (hg : limsup (fun n : ℕ ↦ (‖g n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ 1) :
    limsup (fun n : ℕ ↦ (‖(f * g) n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ 1 := by
  rw [seq_limsup_le_one_iff_forall_gt_one] at hf hg ⊢; intro η hη
  set η' : ℝ := (1 + η) / 2 with hη'_def
  have hη'1 : 1 < η' := by linarith
  have hη'0 : 0 < η' := by linarith
  have hq1 : 1 < η / η' := (one_lt_div hη'0).mpr (by linarith)
  obtain ⟨C₁, hC₁, hfC⟩ := hf η' hη'1; obtain ⟨C₂, hC₂, hgC⟩ := hg η' hη'1
  let D : ℝ := C₁ * C₂ * η' * (η / η' - 1)⁻¹
  have hD : 0 < D := by have : 0 < η / η' - 1 := sub_pos.mpr hq1; positivity
  refine ⟨D, hD, fun n hn ↦ ?_⟩
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b ↦ f a * g b]
  have hterm : ∀ d ∈ n.divisors, ‖f d * g (n / d)‖ ≤ C₁ * C₂ * η' * η' ^ n := fun d hd ↦ by
    have hd_pos := Nat.pos_of_mem_divisors hd; have hd_dvd := Nat.dvd_of_mem_divisors hd
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hsum_le : d + n / d ≤ n + 1 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      obtain ⟨b, hbeq⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
      rw [hbeq] at hprod ⊢; nlinarith
    rw [norm_mul]
    calc ‖f d‖ * ‖g (n / d)‖
        ≤ (C₁ * η' ^ d) * (C₂ * η' ^ (n / d)) :=
          mul_le_mul (hfC d hd_pos) (hgC (n / d) hq_pos) (norm_nonneg _) (by positivity)
      _ ≤ C₁ * C₂ * η' ^ (n + 1) := by
          rw [show (C₁ * η' ^ d) * (C₂ * η' ^ (n / d)) = C₁ * C₂ * η' ^ (d + n / d) by
            rw [pow_add]; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hη'1.le hsum_le) (by positivity)
      _ = C₁ * C₂ * η' * η' ^ n := by rw [pow_succ']; ring
  calc ‖∑ d ∈ n.divisors, f d * g (n / d)‖
      ≤ ∑ _d ∈ n.divisors, C₁ * C₂ * η' * η' ^ n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ (n : ℝ) * (C₁ * C₂ * η' * η' ^ n) := by
        simpa using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_divisors_le_self hn)) (by positivity : 0 ≤ C₁ * C₂ * η' * η' ^ n)
    _ ≤ ((η / η' - 1)⁻¹ * (η / η') ^ n) * (C₁ * C₂ * η' * η' ^ n) :=
        mul_le_mul_of_nonneg_right (nat_cast_le_inv_sub_mul_pow hq1 n) (by positivity)
    _ = D * η ^ n := by
        rw [show ((η / η' - 1)⁻¹ * (η / η') ^ n) * (C₁ * C₂ * η' * η' ^ n) =
          D * ((η / η') ^ n * η' ^ n) by simp only [D]; ring, ← mul_pow, div_mul_cancel₀ _ hη'0.ne']
end SequenceRootGrowthHelpers

/-- Guarded unit root-growth condition on `α : ArithmeticFunction ℂ`, defined in `ℝ≥0∞` as
$\limsup_{m \to \infty} \|(\zeta * \alpha)(m)\|_+^{1/m} \le 1$. -/
def HasUnitRootGrowth (α : ArithmeticFunction ℂ) : Prop :=
  Filter.limsup (fun m : ℕ ↦ (‖((ζ : ArithmeticFunction ℂ) * α) m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)))
    Filter.atTop ≤ 1
theorem hasUnitRootGrowth_def (α : ArithmeticFunction ℂ) : HasUnitRootGrowth α =
    (Filter.limsup (fun m : ℕ ↦ (‖((ζ : ArithmeticFunction ℂ) * α) m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)))
      Filter.atTop ≤ 1) := by rfl
/-- Unfolding equivalence for `ArithmeticFunction.HasUnitRootGrowth`. -/
@[simp, grind =] theorem hasUnitRootGrowth_iff {α : ArithmeticFunction ℂ} : HasUnitRootGrowth α ↔
    Filter.limsup (fun m : ℕ ↦ (‖((ζ : ArithmeticFunction ℂ) * α) m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)))
      Filter.atTop ≤ 1 := by rfl
/-- `HasUnitRootGrowth` is equivalent to upper boundedness of `m ↦ ‖(ζ * α) m‖ ^ (1 / m)` together
with `limsup ≤ 1` in `ℝ`. -/
theorem hasUnitRootGrowth_iff_real {α : ArithmeticFunction ℂ} : HasUnitRootGrowth α ↔
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ ↦ ‖((ζ : ArithmeticFunction ℂ) * α) m‖ ^ (1 / (m : ℝ))) ∧
    Filter.limsup (fun m : ℕ ↦ ‖((ζ : ArithmeticFunction ℂ) * α) m‖ ^ (1 / (m : ℝ)))
      Filter.atTop ≤ 1 := seq_limsup_le_one_iff_real
/-- `HasUnitRootGrowth` is equivalent to exponential upper bounds `‖(ζ * α) m‖ ≤ C * η ^ m`
(`m > 0`) for every `η > 1`. -/
theorem hasUnitRootGrowth_iff_forall_gt_one {α : ArithmeticFunction ℂ} : HasUnitRootGrowth α ↔
    ∀ η : ℝ, 1 < η → ∃ C > 0, ∀ m : ℕ, 0 < m → ‖((ζ : ArithmeticFunction ℂ) * α) m‖ ≤ C * η ^ m :=
  seq_limsup_le_one_iff_forall_gt_one

private theorem coe_zeta_mul_moebius_complex :
    (ζ : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ) = 1 := by
  rw [← coe_coe, ← intCoe_mul, coe_zeta_mul_moebius, intCoe_one]
private theorem moebius_mul_coe_zeta_complex :
    (μ : ArithmeticFunction ℂ) * (ζ : ArithmeticFunction ℂ) = 1 := by
  rw [mul_comm, coe_zeta_mul_moebius_complex]
private theorem seq_limsup_zeta_le_one :
    limsup (fun n : ℕ ↦ (‖(ζ : ArithmeticFunction ℂ) n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ 1 := by
  rw [seq_limsup_le_one_iff_forall_gt_one]; refine fun η hη ↦ ⟨1, one_pos, fun m hm ↦ ?_⟩
  rw [natCoe_apply, zeta_apply_ne hm.ne', Nat.cast_one, norm_one, one_mul]; exact one_le_pow₀ hη.le
private theorem seq_limsup_moebius_le_one :
    limsup (fun n : ℕ ↦ (‖(μ : ArithmeticFunction ℂ) n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ 1 := by
  rw [seq_limsup_le_one_iff_forall_gt_one]; refine fun η hη ↦ ⟨1, one_pos, fun m _ ↦ ?_⟩
  have hnorm : ‖(μ : ArithmeticFunction ℂ) m‖ ≤ 1 := by
    rw [intCoe_apply]; by_cases hsq : Squarefree m
    · rw [moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow,
        norm_neg, norm_one, one_pow]
    · simp [eq_zero_of_pow_eq_zero (n := 2) (by simp [hsq] : μ m ^ 2 = 0)]
  exact hnorm.trans ((one_le_pow₀ hη.le).trans_eq (one_mul _).symm)

/-- By Möbius inversion $\alpha = \mu * (\zeta * \alpha)$ and `#n.divisors ≤ n`,
`α.HasUnitRootGrowth` is equivalent to unit root growth of `α` itself. -/
theorem hasUnitRootGrowth_iff_self {α : ArithmeticFunction ℂ} : HasUnitRootGrowth α ↔
    Filter.limsup (fun n : ℕ ↦ (‖α n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) Filter.atTop ≤ 1 := by
  refine ⟨fun hα ↦ ?_, fun hα ↦ seq_limsup_mul_le_one seq_limsup_zeta_le_one hα⟩
  have hinv : (μ : ArithmeticFunction ℂ) * ((ζ : ArithmeticFunction ℂ) * α) = α := by
    rw [← mul_assoc, moebius_mul_coe_zeta_complex, one_mul]
  exact hinv ▸ seq_limsup_mul_le_one seq_limsup_moebius_le_one hα
/-- Exponential-bound characterization of `α.HasUnitRootGrowth` directly in terms of `‖α n‖`. -/
theorem hasUnitRootGrowth_iff_forall_gt_one_self {α : ArithmeticFunction ℂ} :
    HasUnitRootGrowth α ↔ ∀ η : ℝ, 1 < η → ∃ C > 0, ∀ n : ℕ, 0 < n → ‖α n‖ ≤ C * η ^ n :=
  hasUnitRootGrowth_iff_self.trans seq_limsup_le_one_iff_forall_gt_one
/-- The zero arithmetic function has unit root growth. -/
theorem HasUnitRootGrowth.zero : HasUnitRootGrowth (0 : ArithmeticFunction ℂ) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one]; refine fun η hη ↦ ⟨1, one_pos, fun m _ ↦ ?_⟩
  simp only [mul_zero, zero_apply, norm_zero, one_mul]; exact pow_nonneg (zero_lt_one.trans hη).le m
/-- The Dirichlet multiplicative identity `1 : ArithmeticFunction ℂ` has unit root growth. -/
theorem HasUnitRootGrowth.one : HasUnitRootGrowth (1 : ArithmeticFunction ℂ) := by
  rw [hasUnitRootGrowth_iff, mul_one]; exact seq_limsup_zeta_le_one
/-- Unit root growth is closed under addition. -/
theorem HasUnitRootGrowth.add {α β : ArithmeticFunction ℂ} (hα : HasUnitRootGrowth α)
    (hβ : HasUnitRootGrowth β) : HasUnitRootGrowth (α + β) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one] at hα hβ ⊢
  intro η hη; obtain ⟨C₁, hC₁, h₁⟩ := hα η hη; obtain ⟨C₂, hC₂, h₂⟩ := hβ η hη
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun m hm ↦ ?_⟩; rw [mul_add, add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ m hm) (h₂ m hm)).trans_eq (add_mul _ _ _).symm)
/-- Unit root growth is closed under scalar multiplication by `c : ℂ`. -/
theorem HasUnitRootGrowth.smul {α : ArithmeticFunction ℂ} (c : ℂ) (hα : HasUnitRootGrowth α) :
    HasUnitRootGrowth (c • α) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one] at hα ⊢; intro η hη; obtain ⟨C, hC, h⟩ := hα η hη
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, fun m hm ↦ ?_⟩
  rw [mul_smul_comm, smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul (by linarith) (h m hm) (norm_nonneg _) (by positivity)
/-- Unit root growth is closed under Dirichlet convolution. -/
theorem HasUnitRootGrowth.mul {α β : ArithmeticFunction ℂ} (hα : HasUnitRootGrowth α)
    (hβ : HasUnitRootGrowth β) : HasUnitRootGrowth (α * β) :=
  hasUnitRootGrowth_iff_self.mpr
    (seq_limsup_mul_le_one (hasUnitRootGrowth_iff_self.mp hα) (hasUnitRootGrowth_iff_self.mp hβ))
/-- Unit root growth is closed under least-common-multiple convolution `α □ β`. -/
theorem HasUnitRootGrowth.lcmMul {α β : ArithmeticFunction ℂ} (hα : HasUnitRootGrowth α)
    (hβ : HasUnitRootGrowth β) : HasUnitRootGrowth (α □ β) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one] at hα hβ ⊢
  intro η hη; have hη0 : 0 < η := zero_lt_one.trans hη
  have hsq1 : 1 < √η := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hη
  obtain ⟨C₁, hC₁, h₁⟩ := hα (√η) hsq1; obtain ⟨C₂, hC₂, h₂⟩ := hβ (√η) hsq1
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun m hm ↦ ?_⟩; rw [zeta_mul_lcmMul_apply, norm_mul]
  calc ‖((ζ : ArithmeticFunction ℂ) * α) m‖ * ‖((ζ : ArithmeticFunction ℂ) * β) m‖
      ≤ (C₁ * (√η) ^ m) * (C₂ * (√η) ^ m) :=
        mul_le_mul (h₁ m hm) (h₂ m hm) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * η ^ m := by rw [show (C₁ * (√η) ^ m) * (C₂ * (√η) ^ m) =
        C₁ * C₂ * (√η * √η) ^ m by rw [mul_pow]; ring, Real.mul_self_sqrt hη0.le]
/-- Unit root growth is closed under iterated least-common-multiple powers `lcmPow α r`. -/
theorem HasUnitRootGrowth.lcmPow {α : ArithmeticFunction ℂ} (hα : HasUnitRootGrowth α) (r : ℕ) :
    HasUnitRootGrowth (lcmPow α r) := by
  induction r with
  | zero => rw [lcmPow_zero]; exact .one
  | succ _ ih => rw [lcmPow_succ]; exact hα.lcmMul ih
/-- Negative benchmark witness: `n ↦ 2^n` (`n ≥ 1`) does not satisfy `HasUnitRootGrowth`. -/
theorem not_hasUnitRootGrowth_two_pow :
    ¬ HasUnitRootGrowth ⟨fun n ↦ if n = 0 then 0 else (2 : ℂ) ^ n, rfl⟩ := fun h ↦ by
  obtain ⟨C, _, hC⟩ := (hasUnitRootGrowth_iff_forall_gt_one_self.mp h) (3 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 / 3 by norm_num)).eventually_gt_atTop C)
  have hbound := hC (N + 1) (Nat.succ_pos N)
  change ‖if N + 1 = 0 then (0 : ℂ) else (2 : ℂ) ^ (N + 1)‖ ≤ C * (3 / 2 : ℝ) ^ (N + 1) at hbound
  have h2norm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  simp only [Nat.succ_ne_zero, ↓reduceIte, norm_pow, h2norm] at hbound
  have hdiv : (2 : ℝ) ^ (N + 1) / (3 / 2 : ℝ) ^ (N + 1) ≤ C :=
    (div_le_iff₀ (by positivity)).mpr hbound
  rw [← div_pow, show (2 : ℝ) / (3 / 2) = 4 / 3 by norm_num] at hdiv
  linarith [hN (N + 1) (Nat.le_succ N)]

/-! ### 2. Unit Root Growth of Classical Arithmetic Functions -/

/-- Pointwise evaluation `(ζ * totient) m = m` in `ArithmeticFunction ℂ`. -/
theorem zeta_mul_coe_totient_apply (m : ℕ) :
    ((ζ : ArithmeticFunction ℂ) * (totient : ArithmeticFunction ℂ)) m = (m : ℂ) := by
  rw [← natCoe_mul, zeta_mul_comm, totient_mul_zeta, natCoe_apply, id_apply]
/-- Euler's totient function `(totient : ArithmeticFunction ℂ)` satisfies `HasUnitRootGrowth`. -/
theorem hasUnitRootGrowth_totient : HasUnitRootGrowth (totient : ArithmeticFunction ℂ) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one]
  refine fun η hη ↦ ⟨(η - 1)⁻¹, inv_pos.mpr (sub_pos.mpr hη), fun m _ ↦ ?_⟩
  rw [zeta_mul_coe_totient_apply, norm_natCast]; exact nat_cast_le_inv_sub_mul_pow hη m
/-- Every Jordan totient `(jordanTotient r : ArithmeticFunction ℂ)` has unit root growth. -/
theorem hasUnitRootGrowth_jordanTotient (r : ℕ) :
    HasUnitRootGrowth ((jordanTotient r : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
  rw [coe_jordanTotient_complex_eq_lcmPow_totient]; exact hasUnitRootGrowth_totient.lcmPow r
/-- The Möbius function `(μ : ArithmeticFunction ℂ)` satisfies `HasUnitRootGrowth`. -/
theorem hasUnitRootGrowth_moebius : HasUnitRootGrowth (μ : ArithmeticFunction ℂ) := by
  rw [hasUnitRootGrowth_iff, coe_zeta_mul_moebius_complex]; exact hasUnitRootGrowth_iff_self.mp .one
/-- Reciprocal arithmetic function $\nu_{-1}(n) = n^{-1}$ in `ArithmeticFunction ℂ` (`0` at `0`). -/
noncomputable def invId : ArithmeticFunction ℂ := ⟨fun n ↦ (n : ℂ)⁻¹, by simp⟩
theorem invId_def : invId = ⟨fun n ↦ (n : ℂ)⁻¹, by simp⟩ := by rfl
@[simp, grind =] theorem invId_apply (n : ℕ) : invId n = (n : ℂ)⁻¹ := by rfl
/-- `ArithmeticFunction.invId` is multiplicative. -/
@[arith_mult] theorem isMultiplicative_invId : invId.IsMultiplicative :=
  ⟨by simp, fun {_ _} _ ↦ by simp [mul_comm]⟩
/-- Möbius cancellation `ζ * (μ * invId) = invId` in `ArithmeticFunction ℂ`. -/
@[simp, grind =] theorem zeta_mul_moebius_mul_invId :
    (ζ : ArithmeticFunction ℂ) * ((μ : ArithmeticFunction ℂ) * invId) = invId := by
  rw [← mul_assoc, coe_zeta_mul_moebius_complex, one_mul]
/-- The convolution `μ * invId` satisfies `HasUnitRootGrowth`. -/
theorem hasUnitRootGrowth_moebius_mul_invId :
    HasUnitRootGrowth ((μ : ArithmeticFunction ℂ) * invId) := by
  rw [hasUnitRootGrowth_iff_forall_gt_one]; refine fun η hη ↦ ⟨1, one_pos, fun m hm ↦ ?_⟩
  rw [zeta_mul_moebius_mul_invId, invId_apply, norm_inv, norm_natCast, one_mul]
  exact (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm)).trans (one_le_pow₀ hη.le)
/-- In `ArithmeticFunction ℂ`, `μ * pow 1` equals Euler's totient `totient`. -/
theorem moebius_mul_pow_one_eq_totient :
    (μ : ArithmeticFunction ℂ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) =
      (totient : ArithmeticFunction ℂ) := by
  rw [mul_comm, ← coe_jordanTotient_eq_pow_mul_moebius 1, jordanTotient_one_left]
/-- The convolution `μ * pow 1` satisfies `HasUnitRootGrowth`. -/
theorem hasUnitRootGrowth_moebius_mul_pow_one : HasUnitRootGrowth
    ((μ : ArithmeticFunction ℂ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ)) := by
  rw [moebius_mul_pow_one_eq_totient]; exact hasUnitRootGrowth_totient
end ArithmeticFunction

/-! ### 3. Diagonal Projection-Series Operators on `HolomorphicDiskZero R` -/

namespace Complex
open _root_.Complex
section Helpers
private theorem seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (s : Finset ι) (u : ι → E) : p (∑ i ∈ s, u i) ≤ ∑ i ∈ s, p (u i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith [map_add_le_add p (u i) (∑ x ∈ s, u x)]
private theorem exists_le_closedBallCompacts {R : ℝ} (hR : 0 < R)
    (K : Compacts (ball (0 : ℂ) R)) : ∃ (r : ℝ) (hr₀ : 0 < r) (hr : r < R),
      K ≤ HolomorphicDisk.closedBallCompacts hr₀.le hr := by
  rcases eq_empty_or_nonempty (K : Set (ball (0 : ℂ) R)) with hK0 | hKne
  · refine ⟨R / 2, half_pos hR, half_lt_self hR, fun z hz ↦ ?_⟩
    have hz' : z ∈ (K : Set (ball (0 : ℂ) R)) := hz; rw [hK0] at hz'; exact hz'.elim
  · obtain ⟨z₀, -, hz₀max⟩ := K.isCompact.exists_isMaxOn hKne
      (continuous_norm.comp_continuousOn continuous_subtype_val.continuousOn)
    have hz₀lt : ‖z₀.1‖ < R := mem_ball_zero_iff.mp z₀.2
    set r := max (R / 2) ((‖z₀.1‖ + R) / 2)
    have hr₀ : 0 < r := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
    have hr : r < R := max_lt (half_lt_self hR) (by linarith)
    refine ⟨r, hr₀, hr, fun z hz ↦ (HolomorphicDisk.mem_closedBallCompacts_iff hr₀.le hr).mpr ?_⟩
    exact (hz₀max hz).trans ((by linarith : ‖z₀.1‖ ≤ (‖z₀.1‖ + R) / 2).trans (le_max_right _ _))
private theorem compactSeminorm_mono {R : ℝ} {K₁ K₂ : Compacts (ball (0 : ℂ) R)} (h : K₁ ≤ K₂)
    (f : HolomorphicDisk R) :
    HolomorphicDisk.compactSeminorm K₁ f ≤ HolomorphicDisk.compactSeminorm K₂ f := by
  rw [HolomorphicDisk.compactSeminorm_apply, HolomorphicDisk.compactSeminorm_apply]
  exact ContinuousMap.compactSeminorm_mono (𝕜 := ℂ) (E := ℂ) h f.1
private noncomputable def compactSeminormZero {R : ℝ} (K : Compacts (ball (0 : ℂ) R)) :
    Seminorm ℂ (HolomorphicDiskZero R) :=
  (HolomorphicDisk.compactSeminorm K).comp (HolomorphicDiskZero R).subtype
private theorem withSeminorms_compactSeminormZero (R : ℝ) :
    WithSeminorms (compactSeminormZero (R := R)) :=
  IsInducing.subtypeVal.withSeminorms HolomorphicDisk.withSeminorms_compactSeminorm
private theorem summable_holomorphicDiskZero_of_compactSeminorm {R : ℝ}
    {u : ℕ → HolomorphicDiskZero R} (hu : ∀ K : Compacts (ball (0 : ℂ) R),
      Summable fun n ↦ HolomorphicDisk.compactSeminorm K (u n).1) : Summable u := by
  rw [summable_iff_vanishing]; intro U hU
  obtain ⟨s, ε, hε, hsU⟩ := ((withSeminorms_compactSeminormZero R).mem_nhds_iff 0 U).mp hU
  let K : Compacts (ball (0 : ℂ) R) := s.sup id
  obtain ⟨s₀, hs₀⟩ := (hu K).vanishing (ball_mem_nhds 0 hε)
  refine ⟨s₀, fun t ht ↦ hsU ?_⟩; rw [Seminorm.mem_ball_zero]
  have h0 : (HolomorphicDisk.compactSeminorm (R := R)) =
      SeminormFamily.comp (ContinuousMap.compactSeminorm (X := ball (0 : ℂ) R) ℂ ℂ)
        (HolomorphicDisk R).subtype := funext HolomorphicDisk.compactSeminorm_def
  have h1 := (SeminormFamily.finset_sup_comp HolomorphicDisk.compactSeminorm s
    (HolomorphicDiskZero R).subtype).symm
  have h2 := (SeminormFamily.finset_sup_comp
    (ContinuousMap.compactSeminorm (X := ball (0 : ℂ) R) ℂ ℂ) s (HolomorphicDisk R).subtype).symm
  have h3 : s.sup (ContinuousMap.compactSeminorm (X := ball (0 : ℂ) R) ℂ ℂ) =
      ContinuousMap.compactSeminorm ℂ ℂ K := (ContinuousMap.compactSeminorm_finset_sup s id).symm
  have hsup : (s.sup compactSeminormZero) (∑ n ∈ t, u n) =
      compactSeminormZero K (∑ n ∈ t, u n) := by
    change (s.sup (SeminormFamily.comp _ _)) _ = _
    rw [h1, h0, h2, h3, compactSeminormZero, HolomorphicDisk.compactSeminorm_def]
  have hsum := hs₀ t ht
  rw [mem_ball, dist_zero_right,
    Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ apply_nonneg _ (u n).1)] at hsum
  exact hsup ▸ (seminorm_sum_le (compactSeminormZero K) t u).trans_lt hsum
private theorem compactSeminormZero_le_tsum_of_hasSum {R : ℝ} (K : Compacts (ball (0 : ℂ) R))
    {u : ℕ → HolomorphicDiskZero R} {f : HolomorphicDiskZero R} (hsum : HasSum u f) {a : ℕ → ℝ}
    (ha : Summable a) (hle : ∀ n : ℕ, compactSeminormZero K (u n) ≤ a n) :
    compactSeminormZero K f ≤ ∑' n : ℕ, a n :=
  le_of_tendsto_of_tendsto
    (((withSeminorms_compactSeminormZero R).continuous_seminorm K |>.tendsto f).comp
      hsum.tendsto_sum_nat) ha.hasSum.tendsto_sum_nat
    (.of_forall fun N ↦ (seminorm_sum_le (compactSeminormZero K) (Finset.range N) u).trans
      (Finset.sum_le_sum fun n _ ↦ hle n))

/-- At level `0`, `projOpZero R 0` vanishes identically. -/
@[simp, grind =] theorem projOpZero_zero (R : ℝ) : projOpZero R 0 = 0 := by
  ext f z; change ((projOpZero R 0 f : HolomorphicDisk R)).1 z = 0; simp
/-- Finite-support evaluation of $\sum_{n=0}^\infty \alpha(n) P_0(n) e_m$ (`m ≠ 0`). -/
theorem hasSum_projOpZero_monomialDiskZero (R : ℝ) (α : ArithmeticFunction ℂ) {m : ℕ}
    (hm : m ≠ 0) : HasSum (fun n : ℕ ↦ α n • projOpZero R n (monomialDiskZero R m hm))
      ((((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm) := by
  have hsupp : ∀ n ∉ m.divisors, α n • projOpZero R n (monomialDiskZero R m hm) = 0 := fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [projOpZero_monomialDiskZero (Nat.pos_of_ne_zero hn0) hm,
        show ¬ n ∣ m from fun hd ↦ hn (Nat.mem_divisors.mpr ⟨hd, hm⟩)]
  have hval : ∑ n ∈ m.divisors, α n • projOpZero R n (monomialDiskZero R m hm) =
      (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm := by
    rw [ArithmeticFunction.coe_zeta_mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [projOpZero_monomialDiskZero (Nat.pos_of_mem_divisors hn) hm,
      ite_eq_left (Nat.dvd_of_mem_divisors hn)]
  exact hval ▸ hasSum_sum_of_ne_finset_zero hsupp
/-- Constant-monomial ($m = 0$) projection series in `HolomorphicDisk R`: if `Summable (α ·)`,
$\sum_{n=0}^\infty \alpha(n) P_0(n) e_0$ converges to $(\sum_{n=0}^\infty \alpha(n)) e_0$. -/
theorem hasSum_projOp_monomialDisk_zero (R : ℝ) {α : ArithmeticFunction ℂ}
    (hα : Summable (fun n : ℕ ↦ α n)) :
    HasSum (fun n : ℕ ↦ α n • projOp R 0 n (monomialDisk R 0))
      ((∑' n : ℕ, α n) • monomialDisk R 0) := by
  let L : ℂ →L[ℂ] HolomorphicDisk R := (ContinuousLinearMap.id ℂ ℂ).smulRight (monomialDisk R 0)
  refine (hα.hasSum.mapL L).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0; · simp [L]
  simp [L, projOp_monomialDisk (Nat.pos_of_ne_zero hn0) 0 0, Nat.ModEq]

private noncomputable def projOpZeroTsumLinear {R : ℝ} {α : ArithmeticFunction ℂ}
    (hsum : ∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f)) :
    HolomorphicDiskZero R →ₗ[ℂ] HolomorphicDiskZero R where
  toFun f := ∑' n : ℕ, α n • projOpZero R n f
  map_add' f g :=
    (((hsum f).hasSum.add (hsum g).hasSum).congr_fun fun n ↦ by rw [map_add, smul_add]).tsum_eq
  map_smul' c f := by
    simp only [RingHom.id_apply]
    exact (((hsum f).hasSum.const_smul c).congr_fun fun n ↦ by
      rw [ContinuousLinearMap.map_smul, smul_comm]).tsum_eq
private theorem projOpZero_series_closedBall_bound {R r : ℝ} (hr₀ : 0 < r) (hr : r < R)
    {α : ArithmeticFunction ℂ} (hα : ArithmeticFunction.HasUnitRootGrowth α) :
    ∃ (r₂ : ℝ) (hr₂₀ : 0 ≤ r₂) (hr₂ : r₂ < R) (a : ℕ → ℝ), Summable a ∧ (∀ n : ℕ, 0 ≤ a n) ∧
      ∀ (f : HolomorphicDiskZero R) (n : ℕ),
        HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀.le hr)
          (α n • projOpZero R n f).1 ≤ a n *
            HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀ hr₂) f.1 := by
  set r₁ : ℝ := (2 * r + R) / 3 with hr₁_def; set r₂ : ℝ := (r + 2 * R) / 3 with hr₂_def
  have hr₁₀ : 0 < r₁ := by linarith
  have hrr₁ : r < r₁ := by linarith
  have hr₁₂ : r₁ < r₂ := by linarith
  have hr₂ : r₂ < R := by linarith
  have hr₂₀ : 0 < r₂ := hr₁₀.trans hr₁₂; have hrr₂ : r < r₂ := hrr₁.trans hr₁₂
  obtain ⟨C, hC, hαC⟩ := (ArithmeticFunction.hasUnitRootGrowth_iff_forall_gt_one_self.mp hα)
    (r₁ / r) ((one_lt_div hr₀).mpr hrr₁)
  have hα_all : ∀ n : ℕ, ‖α n‖ ≤ C * (r₁ / r) ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0; · simp [hC.le]
    exact hαC n (Nat.pos_of_ne_zero hn0)
  have hq₀ : 0 ≤ r₁ / r₂ := div_nonneg hr₁₀.le hr₂₀.le
  have hq₁ : r₁ / r₂ < 1 := (div_lt_one hr₂₀).mpr hr₁₂
  have hden : 0 < 1 - r / r₂ := sub_pos.mpr ((div_lt_one hr₂₀).mpr hrr₂)
  let a : ℕ → ℝ := fun n ↦ (C / (1 - r / r₂)) * (r₁ / r₂) ^ n
  refine ⟨r₂, hr₂₀.le, hr₂, a, (summable_geometric_of_lt_one hq₀ hq₁).mul_left _,
    fun n ↦ mul_nonneg (div_nonneg hC.le hden.le) (pow_nonneg hq₀ n), fun f n ↦ ?_⟩
  rw [Submodule.coe_smul_of_tower, map_smul_eq_mul]
  have hp := compactSeminorm_closedBall_projOpZero_le hr₀ hrr₂ hr₂ n f
  have hpow : (r₁ / r) ^ n * (r / r₂) ^ n = (r₁ / r₂) ^ n := by
    rw [← mul_pow, div_mul_div_cancel₀ hr₀.ne']
  calc ‖α n‖ * HolomorphicDisk.compactSeminorm
        (HolomorphicDisk.closedBallCompacts hr₀.le (hrr₂.trans hr₂)) (projOpZero R n f).1
      ≤ (C * (r₁ / r) ^ n) *
          (HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f.1 *
            ((r / r₂) ^ n / (1 - r / r₂))) :=
        mul_le_mul (hα_all n) hp (apply_nonneg _ _) (by positivity)
    _ = a n * HolomorphicDisk.compactSeminorm
          (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f.1 := by
        rw [show (C * (r₁ / r) ^ n) * (HolomorphicDisk.compactSeminorm
          (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f.1 * ((r / r₂) ^ n / (1 - r / r₂))) =
          (C / (1 - r / r₂) * ((r₁ / r) ^ n * (r / r₂) ^ n)) * HolomorphicDisk.compactSeminorm
          (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f.1 by ring, hpow]
private theorem summable_and_continuous_of_hasUnitRootGrowth {R : ℝ} (hR : 0 < R)
    {α : ArithmeticFunction ℂ} (hα : ArithmeticFunction.HasUnitRootGrowth α) :
    (∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f)) ∧
      Continuous (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f) := by
  have hsum : ∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f) := by
    intro f; refine summable_holomorphicDiskZero_of_compactSeminorm fun K ↦ ?_
    obtain ⟨r, hr₀, hr, hKr⟩ := exists_le_closedBallCompacts hR K
    obtain ⟨r₂, hr₂₀, hr₂, a, ha, _, hbound⟩ := projOpZero_series_closedBall_bound hr₀ hr hα
    let C₂ := HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀ hr₂) f.1
    exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
      (fun n ↦ (compactSeminorm_mono hKr _).trans (hbound f n)) (ha.mul_right C₂)
  let L := projOpZeroTsumLinear hsum
  refine ⟨hsum, WithSeminorms.continuous_of_isBounded (withSeminorms_compactSeminormZero R)
    (withSeminorms_compactSeminormZero R) L fun K ↦ ?_⟩
  obtain ⟨r, hr₀, hr, hKr⟩ := exists_le_closedBallCompacts hR K
  obtain ⟨r₂, hr₂₀, hr₂, a, ha, ha_nn, hbound⟩ := projOpZero_series_closedBall_bound hr₀ hr hα
  let K₂ := HolomorphicDisk.closedBallCompacts hr₂₀ hr₂
  refine ⟨{K₂}, ⟨∑' n : ℕ, a n, tsum_nonneg ha_nn⟩, fun f ↦ ?_⟩
  rw [Seminorm.comp_apply, Finset.sup_singleton]
  change compactSeminormZero K (L f) ≤ (∑' n : ℕ, a n) * compactSeminormZero K₂ f
  exact (compactSeminormZero_le_tsum_of_hasSum K (hsum f).hasSum
    (ha.mul_right (compactSeminormZero K₂ f)) fun n ↦
      (compactSeminorm_mono hKr _).trans (hbound f n)).trans_eq tsum_mul_right
private theorem clm_of_summable_and_continuous {R : ℝ} {α : ArithmeticFunction ℂ}
    (hsum : ∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f))
    (hcont : Continuous (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f)) :
    ∃ T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R,
      ∀ f : HolomorphicDiskZero R, HasSum (fun n : ℕ ↦ α n • projOpZero R n f) (T f) :=
  ⟨⟨projOpZeroTsumLinear hsum, hcont⟩, fun f ↦ (hsum f).hasSum⟩
private theorem hasUnitRootGrowth_of_exists_clm {R : ℝ} (hR : 0 < R) {α : ArithmeticFunction ℂ}
    {T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R}
    (hT : ∀ (m : ℕ) (hm : m ≠ 0), T (monomialDiskZero R m hm) =
      (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm) :
    ArithmeticFunction.HasUnitRootGrowth α := by
  let g : HolomorphicDiskZero R := T (testGeomDiskZero hR)
  have htaylor : ∀ {k : ℕ}, k ≠ 0 →
      taylorCoeffDisk hR k g.1 = (R : ℂ)⁻¹ ^ k * (((ζ : ArithmeticFunction ℂ) * α) k) := by
    intro k hk
    let φ : HolomorphicDiskZero R →L[ℂ] ℂ :=
      (taylorCoeffDiskCLM hR k).comp (HolomorphicDiskZero R).subtypeL
    have huniq := (((hasSum_testGeomDiskZero hR).mapL T).mapL φ |>.congr_fun fun m ↦ ?_).unique
      (hasSum_ite_eq k ((R : ℂ)⁻¹ ^ k * (((ζ : ArithmeticFunction ℂ) * α) k)))
    · simpa only [φ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        taylorCoeffDiskCLM_apply] using huniq
    · by_cases hm0 : m = 0
      · subst hm0; simp [hk.symm]
      · simp only [hm0, ↓reduceDIte, ContinuousLinearMap.map_smul, hT m hm0, smul_smul, φ,
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_monomialDiskZero,
          taylorCoeffDiskCLM_apply, taylorCoeffDisk_monomialDisk hR]
        by_cases hmk : m = k; · subst hmk; simp
        simp [hmk, Ne.symm hmk]
  rw [ArithmeticFunction.hasUnitRootGrowth_iff_forall_gt_one]
  intro η hη; have hη0 : 0 < η := zero_lt_one.trans hη
  set r : ℝ := R / η with hr_def
  have hr₀ : 0 < r := div_pos hR hη0; have hr : r < R := div_lt_self hR hη
  set M := HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀.le hr) g.1
  have hM₀ : 0 ≤ M := apply_nonneg _ _
  refine ⟨M + 1, by linarith, fun m hm ↦ ?_⟩
  have hcauchy := norm_taylorCoeffDisk_mul_pow_le hR hr₀ hr m g.1
  rw [htaylor hm.ne', norm_mul, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hR.le] at hcauchy
  have hcancel : R⁻¹ ^ m * r ^ m = (η ^ m)⁻¹ := by
    rw [← mul_pow, hr_def, show R⁻¹ * (R / η) = η⁻¹ by field_simp [hR.ne'], inv_pow]
  rw [mul_right_comm, hcancel, mul_comm, ← div_eq_mul_inv] at hcauchy
  exact ((div_le_iff₀ (pow_pos hη0 m)).mp hcauchy).trans
    (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hη0.le m))
end Helpers

/-! ### 4. Equivalence of Root Growth, Diagonal Multipliers, and Projection Series -/

section Equivalence
variable {R : ℝ}
/-- Equivalence of `α.HasUnitRootGrowth` and existence of a continuous diagonal multiplier on
`HolomorphicDiskZero R` (`0 < R`) with eigenvalues `((ζ * α) m)` on `monomialDiskZero R m hm`. -/
theorem hasUnitRootGrowth_iff_exists_clm (hR : 0 < R) (α : ArithmeticFunction ℂ) :
    ArithmeticFunction.HasUnitRootGrowth α ↔
      ∃ T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R,
        ∀ (m : ℕ) (hm : m ≠ 0), T (monomialDiskZero R m hm) =
          (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm := by
  refine ⟨fun hα ↦ ?_, fun ⟨_, hT⟩ ↦ hasUnitRootGrowth_of_exists_clm hR hT⟩
  obtain ⟨hsum, hcont⟩ := summable_and_continuous_of_hasUnitRootGrowth hR hα
  obtain ⟨T, hT⟩ := clm_of_summable_and_continuous hsum hcont
  exact ⟨T, fun m hm ↦ (hT _).unique (hasSum_projOpZero_monomialDiskZero R α hm)⟩
/-- Equivalence of `α.HasUnitRootGrowth` and summability plus continuity of
$f \mapsto \sum_{n=0}^\infty \alpha(n) P_0(n) f$ on `HolomorphicDiskZero R` (`0 < R`). -/
theorem hasUnitRootGrowth_iff_summable_and_continuous (hR : 0 < R) (α : ArithmeticFunction ℂ) :
    ArithmeticFunction.HasUnitRootGrowth α ↔
      (∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f)) ∧
        Continuous (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f) := by
  refine ⟨summable_and_continuous_of_hasUnitRootGrowth hR, fun ⟨hsum, hcont⟩ ↦ ?_⟩
  obtain ⟨_, hT⟩ := clm_of_summable_and_continuous hsum hcont
  exact hasUnitRootGrowth_of_exists_clm hR fun m hm ↦
    (hT _).unique (hasSum_projOpZero_monomialDiskZero R α hm)
/-- Equivalence of existence of a continuous diagonal multiplier with eigenvalues `((ζ * α) m)` and
summability plus continuity of the projection series on `HolomorphicDiskZero R` (`0 < R`). -/
theorem exists_clm_monomialDiskZero_iff_summable_and_continuous (hR : 0 < R)
    (α : ArithmeticFunction ℂ) :
    (∃ T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R,
      ∀ (m : ℕ) (hm : m ≠ 0), T (monomialDiskZero R m hm) =
        (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm) ↔
      (∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f)) ∧
        Continuous (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f) :=
  (hasUnitRootGrowth_iff_exists_clm hR α).symm.trans
    (hasUnitRootGrowth_iff_summable_and_continuous hR α)
/-- Equivalence of `α.HasUnitRootGrowth` and existence of `T : HolomorphicDiskZero R →L[ℂ]
HolomorphicDiskZero R` (`0 < R`) with `HasSum (fun n ↦ α n • projOpZero R n f) (T f)` for all `f`.
-/
theorem hasUnitRootGrowth_iff_exists_clm_hasSum (hR : 0 < R) (α : ArithmeticFunction ℂ) :
    ArithmeticFunction.HasUnitRootGrowth α ↔
      ∃ T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R,
        ∀ f : HolomorphicDiskZero R, HasSum (fun n : ℕ ↦ α n • projOpZero R n f) (T f) := by
  rw [hasUnitRootGrowth_iff_summable_and_continuous hR α]
  refine ⟨fun ⟨hsum, hcont⟩ ↦ clm_of_summable_and_continuous hsum hcont, fun ⟨T, hT⟩ ↦ ?_⟩
  refine ⟨fun f ↦ (hT f).summable, ?_⟩
  have heq : (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f) = T :=
    funext fun f ↦ (hT f).tsum_eq
  rw [heq]; exact T.continuous
/-- Three-way `List.TFAE` characterization of continuous diagonal projection-series operators on
`HolomorphicDiskZero R` (`0 < R`). -/
theorem hasUnitRootGrowth_tfae (hR : 0 < R) (α : ArithmeticFunction ℂ) :
    [ArithmeticFunction.HasUnitRootGrowth α,
      ∃ T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R,
        ∀ (m : ℕ) (hm : m ≠ 0), T (monomialDiskZero R m hm) =
          (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm,
      (∀ f : HolomorphicDiskZero R, Summable (fun n : ℕ ↦ α n • projOpZero R n f)) ∧
        Continuous (fun f : HolomorphicDiskZero R ↦ ∑' n : ℕ, α n • projOpZero R n f)].TFAE := by
  tfae_have 1 → 3 := summable_and_continuous_of_hasUnitRootGrowth hR
  tfae_have 3 → 2 := fun ⟨hsum, hcont⟩ ↦ by
    obtain ⟨T, hT⟩ := clm_of_summable_and_continuous hsum hcont
    exact ⟨T, fun m hm ↦ (hT _).unique (hasSum_projOpZero_monomialDiskZero R α hm)⟩
  tfae_have 2 → 1 := fun ⟨_, hT⟩ ↦ hasUnitRootGrowth_of_exists_clm hR hT
  tfae_finish
end Equivalence

/-! ### 5. The Operator $\mathcal{P}(\alpha)$ (`diagSeriesOp`) and LCM Algebra Homomorphism -/

section DiagSeriesOp
variable {R : ℝ}
/-- Continuous linear diagonal projection-series operator $\mathcal{P}(\alpha) : H_0 \to H_0$
(`0 < R`) defined for `α.HasUnitRootGrowth` by $\sum_{n=0}^\infty \alpha(n) P_0(n) f$. -/
noncomputable def diagSeriesOp (hR : 0 < R) (α : ArithmeticFunction ℂ)
    (hα : ArithmeticFunction.HasUnitRootGrowth α) :
    HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R :=
  ⟨projOpZeroTsumLinear (summable_and_continuous_of_hasUnitRootGrowth hR hα).1,
    (summable_and_continuous_of_hasUnitRootGrowth hR hα).2⟩
/-- Pointwise series expansion of `diagSeriesOp hR α hα f` in `HolomorphicDiskZero R`. -/
theorem diagSeriesOp_apply_eq_tsum (hR : 0 < R) (α : ArithmeticFunction ℂ)
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (f : HolomorphicDiskZero R) :
    diagSeriesOp hR α hα f = ∑' n : ℕ, α n • projOpZero R n f := by rfl
theorem diagSeriesOp_def (hR : 0 < R) (α : ArithmeticFunction ℂ)
    (hα : ArithmeticFunction.HasUnitRootGrowth α) :
    (diagSeriesOp hR α hα : HolomorphicDiskZero R → HolomorphicDiskZero R) =
      fun f ↦ ∑' n : ℕ, α n • projOpZero R n f := by rfl
/-- Unconditional convergence of $\sum_{n=0}^\infty \alpha(n) P_0(n) f$ to `diagSeriesOp hR α hα f`.
-/
theorem hasSum_projOpZero_diagSeriesOp (hR : 0 < R) (α : ArithmeticFunction ℂ)
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (f : HolomorphicDiskZero R) :
    HasSum (fun n : ℕ ↦ α n • projOpZero R n f) (diagSeriesOp hR α hα f) :=
  ((summable_and_continuous_of_hasUnitRootGrowth hR hα).1 f).hasSum
/-- Congruence of `diagSeriesOp` with respect to equality of arithmetic functions. -/
theorem diagSeriesOp_congr (hR : 0 < R) {α β : ArithmeticFunction ℂ}
    {hα : ArithmeticFunction.HasUnitRootGrowth α}
    (h : α = β) (hβ : ArithmeticFunction.HasUnitRootGrowth β) :
    diagSeriesOp hR α hα = diagSeriesOp hR β hβ := by subst h; rfl
/-- Diagonal action $\mathcal{P}(\alpha)(z^m) = (\zeta * \alpha)(m) z^m$ (`m ≠ 0`). -/
@[simp, grind =] theorem diagSeriesOp_monomialDiskZero (hR : 0 < R) (α : ArithmeticFunction ℂ)
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (m : ℕ) (hm : m ≠ 0) :
    diagSeriesOp hR α hα (monomialDiskZero R m hm) =
      (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm :=
  (hasSum_projOpZero_diagSeriesOp hR α hα _).unique (hasSum_projOpZero_monomialDiskZero R α hm)
/-- Uniqueness of `diagSeriesOp hR α hα` by its action on `monomialDiskZero R m hm`. -/
theorem eq_diagSeriesOp_of_monomialDiskZero (hR : 0 < R) {α : ArithmeticFunction ℂ}
    (hα : ArithmeticFunction.HasUnitRootGrowth α)
    {T : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R}
    (hT : ∀ (m : ℕ) (hm : m ≠ 0), T (monomialDiskZero R m hm) =
      (((ζ : ArithmeticFunction ℂ) * α) m) • monomialDiskZero R m hm) : T = diagSeriesOp hR α hα :=
  clm_ext_monomialDiskZero.mpr fun m hm ↦ by rw [hT m hm, diagSeriesOp_monomialDiskZero]
/-- At `0`, `diagSeriesOp` vanishes identically. -/
@[simp, grind =] theorem diagSeriesOp_zero (hR : 0 < R) :
    diagSeriesOp hR 0 ArithmeticFunction.HasUnitRootGrowth.zero = 0 :=
  clm_ext_monomialDiskZero.mpr fun _ _ ↦ by simp
/-- At `1`, `diagSeriesOp` is the identity operator on `HolomorphicDiskZero R`. -/
@[simp, grind =] theorem diagSeriesOp_one (hR : 0 < R) :
    diagSeriesOp hR 1 ArithmeticFunction.HasUnitRootGrowth.one =
      ContinuousLinearMap.id ℂ (HolomorphicDiskZero R) :=
  clm_ext_monomialDiskZero.mpr fun _ hm ↦ by simp [ArithmeticFunction.zeta_apply_ne hm]
/-- Linearity of `diagSeriesOp` with respect to addition of arithmetic functions. -/
theorem diagSeriesOp_add (hR : 0 < R) {α β : ArithmeticFunction ℂ}
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (hβ : ArithmeticFunction.HasUnitRootGrowth β) :
    diagSeriesOp hR (α + β) (hα.add hβ) = diagSeriesOp hR α hα + diagSeriesOp hR β hβ :=
  clm_ext_monomialDiskZero.mpr fun _ _ ↦ by simp [mul_add, add_smul]
/-- Linearity of `diagSeriesOp` with respect to scalar multiplication. -/
theorem diagSeriesOp_smul (hR : 0 < R) (c : ℂ) {α : ArithmeticFunction ℂ}
    (hα : ArithmeticFunction.HasUnitRootGrowth α) :
    diagSeriesOp hR (c • α) (hα.smul c) = c • diagSeriesOp hR α hα :=
  clm_ext_monomialDiskZero.mpr fun _ _ ↦ by simp [smul_smul]
/-- Homomorphism identity $\mathcal{P}(\alpha \mathbin{\square} \beta) =
\mathcal{P}(\alpha) \mathcal{P}(\beta)$. -/
theorem diagSeriesOp_lcmMul (hR : 0 < R) {α β : ArithmeticFunction ℂ}
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (hβ : ArithmeticFunction.HasUnitRootGrowth β) :
    diagSeriesOp hR (α □ β) (hα.lcmMul hβ) = diagSeriesOp hR α hα * diagSeriesOp hR β hβ := by
  rw [clm_ext_monomialDiskZero]; intro m hm
  rw [diagSeriesOp_monomialDiskZero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    diagSeriesOp_monomialDiskZero, ContinuousLinearMap.map_smul, diagSeriesOp_monomialDiskZero,
    ArithmeticFunction.zeta_mul_lcmMul_apply, smul_smul, mul_comm]
/-- Iterated lcm-power identity $\mathcal{P}(\alpha^{\square r}) = \mathcal{P}(\alpha)^r$. -/
theorem diagSeriesOp_lcmPow (hR : 0 < R) {α : ArithmeticFunction ℂ}
    (hα : ArithmeticFunction.HasUnitRootGrowth α) (r : ℕ) :
    diagSeriesOp hR (ArithmeticFunction.lcmPow α r) (hα.lcmPow r) = (diagSeriesOp hR α hα) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def,
      diagSeriesOp_congr hR (ArithmeticFunction.lcmPow_zero α) .one, diagSeriesOp_one]
  | succ r ih =>
    rw [pow_succ',
      diagSeriesOp_congr hR (ArithmeticFunction.lcmPow_succ α r) (hα.lcmMul (hα.lcmPow r)),
      diagSeriesOp_lcmMul hR hα (hα.lcmPow r), ih]
end DiagSeriesOp

/-! ### 6. Concrete Operator Identifications and Source-Discrepancy Analysis -/

section ConcreteIdentifications
variable {R : ℝ}
/-- Representation of the Euler differential operator: $\mathcal{P}(\varphi) = \theta$. -/
theorem diagSeriesOp_totient (hR : 0 < R) :
    diagSeriesOp hR (ArithmeticFunction.totient : ArithmeticFunction ℂ)
      ArithmeticFunction.hasUnitRootGrowth_totient = eulerOp R := by
  rw [clm_ext_monomialDiskZero]; intro m hm
  rw [diagSeriesOp_monomialDiskZero, ArithmeticFunction.zeta_mul_coe_totient_apply,
    eulerOp_monomialDiskZero]
/-- Representation of powers of the Euler operator via Jordan's totients:
$\mathcal{P}(J_r) = \theta^r$. -/
theorem diagSeriesOp_jordanTotient (hR : 0 < R) (r : ℕ) :
    diagSeriesOp hR
      ((ArithmeticFunction.jordanTotient r : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
      (ArithmeticFunction.hasUnitRootGrowth_jordanTotient r) = (eulerOp R) ^ r := by
  rw [diagSeriesOp_congr hR (ArithmeticFunction.coe_jordanTotient_complex_eq_lcmPow_totient r)
      (ArithmeticFunction.hasUnitRootGrowth_totient.lcmPow r),
    diagSeriesOp_lcmPow hR ArithmeticFunction.hasUnitRootGrowth_totient r, diagSeriesOp_totient]
/-- Rank-one projection $e_1 \otimes e_1 : H_0 \to H_0$ (`0 < R`) sending $f \mapsto f'(0)\, z$. -/
noncomputable def rankOneMonomialOneOp (hR : 0 < R) :
    HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R :=
  ((taylorCoeffDiskCLM hR 1).comp (HolomorphicDiskZero R).subtypeL).smulRight
    (monomialDiskZero R 1 one_ne_zero)
theorem rankOneMonomialOneOp_def (hR : 0 < R) : rankOneMonomialOneOp hR =
    ((taylorCoeffDiskCLM hR 1).comp (HolomorphicDiskZero R).subtypeL).smulRight
      (monomialDiskZero R 1 one_ne_zero) := by rfl
/-- Evaluation of `rankOneMonomialOneOp hR` on `f : HolomorphicDiskZero R`. -/
@[grind =] theorem rankOneMonomialOneOp_apply (hR : 0 < R) (f : HolomorphicDiskZero R) :
    rankOneMonomialOneOp hR f = taylorCoeffDisk hR 1 f.1 • monomialDiskZero R 1 one_ne_zero := by
  rw [rankOneMonomialOneOp_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, taylorCoeffDiskCLM_apply]
/-- Pointwise evaluation `(rankOneMonomialOneOp hR f)(z) = f'(0) * z` on `ball (0 : ℂ) R`. -/
@[simp, grind =] theorem rankOneMonomialOneOp_apply_eval (hR : 0 < R) (f : HolomorphicDiskZero R)
    (z : ball (0 : ℂ) R) :
    (rankOneMonomialOneOp hR f).1.1 z = deriv (diskZeroExtend R f.1.1) 0 * z.1 := by
  rw [rankOneMonomialOneOp_apply]
  simp only [Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, monomialDiskZero_apply,
    smul_eq_mul, pow_one, taylorCoeffDisk_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
    div_one]
/-- Action of `rankOneMonomialOneOp hR` on positive-degree monomials (`m ≠ 0`). -/
@[simp, grind =] theorem rankOneMonomialOneOp_monomialDiskZero (hR : 0 < R) (m : ℕ) (hm : m ≠ 0) :
    rankOneMonomialOneOp hR (monomialDiskZero R m hm) =
      if m = 1 then monomialDiskZero R 1 one_ne_zero else 0 := by
  rw [rankOneMonomialOneOp_apply, coe_monomialDiskZero, taylorCoeffDisk_monomialDisk hR]
  by_cases hm1 : m = 1; · subst hm1; simp
  simp [hm1, Ne.symm hm1]
/-- `rankOneMonomialOneOp hR` is idempotent: $(e_1 \otimes e_1)^2 = e_1 \otimes e_1$. -/
theorem rankOneMonomialOneOp_sq (hR : 0 < R) :
    rankOneMonomialOneOp hR ^ 2 = rankOneMonomialOneOp hR := by
  rw [sq, clm_ext_monomialDiskZero]; intro m hm
  by_cases hm1 : m = 1; · subst hm1; simp [ContinuousLinearMap.mul_def]
  simp [hm1, ContinuousLinearMap.mul_def]
/-- Representation of $e_1 \otimes e_1$ via the Möbius function: $\mathcal{P}(\mu) = e_1 \otimes
e_1$. -/
theorem diagSeriesOp_moebius (hR : 0 < R) :
    diagSeriesOp hR (μ : ArithmeticFunction ℂ) ArithmeticFunction.hasUnitRootGrowth_moebius =
      rankOneMonomialOneOp hR := by
  have hzm : (ζ : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ) = 1 := by
    rw [← ArithmeticFunction.coe_coe, ← ArithmeticFunction.intCoe_mul,
      ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.intCoe_one]
  rw [clm_ext_monomialDiskZero]; intro m hm
  rw [diagSeriesOp_monomialDiskZero, hzm, rankOneMonomialOneOp_monomialDiskZero]
  by_cases hm1 : m = 1; · subst hm1; simp
  simp [hm1]
/-- Representation of $I U^*$ via $\mu * \nu_{-1}$: $\mathcal{P}(\mu * \nu_{-1}) = I U^*$. -/
theorem diagSeriesOp_moebius_mul_invId (hR : 0 < R) :
    diagSeriesOp hR ((μ : ArithmeticFunction ℂ) * ArithmeticFunction.invId)
      ArithmeticFunction.hasUnitRootGrowth_moebius_mul_invId = integralBackwardShiftOp hR := by
  rw [clm_ext_monomialDiskZero]; intro m hm
  rw [diagSeriesOp_monomialDiskZero, ArithmeticFunction.zeta_mul_moebius_mul_invId,
    ArithmeticFunction.invId_apply, integralBackwardShiftOp_monomialDiskZero]
/-- Right-inverse identity $\theta (I U^*) = 1$ on `HolomorphicDiskZero R` (`0 < R`). -/
@[simp, grind =] theorem eulerOp_mul_integralBackwardShiftOp (hR : 0 < R) :
    eulerOp R * integralBackwardShiftOp hR = 1 :=
  clm_ext_monomialDiskZero.mpr fun m hm ↦ by
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hm)]
/-- Left-inverse identity $(I U^*) \theta = 1$ on `HolomorphicDiskZero R` (`0 < R`). -/
@[simp, grind =] theorem integralBackwardShiftOp_mul_eulerOp (hR : 0 < R) :
    integralBackwardShiftOp hR * eulerOp R = 1 :=
  clm_ext_monomialDiskZero.mpr fun m hm ↦ by
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hm)]
/-- Evaluating `diagSeriesOp` at $\mu * \nu_1$ yields `eulerOp R` ($\theta$), since
$\mu * \nu_1 = \varphi$. -/
theorem diagSeriesOp_moebius_mul_pow_one (hR : 0 < R) :
    diagSeriesOp hR ((μ : ArithmeticFunction ℂ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ))
      ArithmeticFunction.hasUnitRootGrowth_moebius_mul_pow_one = eulerOp R := by
  rw [diagSeriesOp_congr hR ArithmeticFunction.moebius_mul_pow_one_eq_totient
      ArithmeticFunction.hasUnitRootGrowth_totient, diagSeriesOp_totient]
/-- On $z^2 \in H_0$ (`0 < R`), $\mathcal{P}(\mu * \nu_1)(z^2) \ne (I U^*)(z^2)$. -/
theorem diagSeriesOp_moebius_mul_pow_one_monomialDiskZero_two_ne (hR : 0 < R) :
    diagSeriesOp hR ((μ : ArithmeticFunction ℂ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ))
      ArithmeticFunction.hasUnitRootGrowth_moebius_mul_pow_one (monomialDiskZero R 2 (by decide)) ≠
      integralBackwardShiftOp hR (monomialDiskZero R 2 (by decide)) := fun h ↦ by
  rw [diagSeriesOp_moebius_mul_pow_one, eulerOp_monomialDiskZero,
    integralBackwardShiftOp_monomialDiskZero] at h
  have hc := congrArg ((taylorCoeffDiskCLM hR 2).comp (HolomorphicDiskZero R).subtypeL) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_smul,
    Submodule.subtypeL_apply, coe_monomialDiskZero, taylorCoeffDiskCLM_apply,
    taylorCoeffDisk_monomialDisk hR, ↓reduceIte, smul_eq_mul, mul_one, Nat.cast_ofNat] at hc
  norm_num at hc
/-- For every `0 < R`, `eulerOp R ≠ integralBackwardShiftOp hR`. -/
theorem eulerOp_ne_integralBackwardShiftOp (hR : 0 < R) :
    eulerOp R ≠ integralBackwardShiftOp hR := fun h ↦
  diagSeriesOp_moebius_mul_pow_one_monomialDiskZero_two_ne hR <| by
    rw [diagSeriesOp_moebius_mul_pow_one, h]
/-- Refutation of the literal identity $\mathcal{P}(\mu * \nu_1) = I U^*$ for every `0 < R`. -/
theorem diagSeriesOp_moebius_mul_pow_one_ne_integralBackwardShiftOp (hR : 0 < R) :
    diagSeriesOp hR ((μ : ArithmeticFunction ℂ) * (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ))
      ArithmeticFunction.hasUnitRootGrowth_moebius_mul_pow_one ≠ integralBackwardShiftOp hR := by
  rw [diagSeriesOp_moebius_mul_pow_one]; exact eulerOp_ne_integralBackwardShiftOp hR
end ConcreteIdentifications
end Complex
end Papers.arxiv_1804_08103
