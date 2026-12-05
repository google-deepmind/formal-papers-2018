module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Papers.arxiv_1810_12791.MainIterator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Bounds for Roth's Theorem via Almost-Periodicity

Formalizes Section 5 (Theorem 5.8), Section 2 (Theorem 2.1 `\label{thm:rothCounting}`), and
Section 1 (Theorem 1.1 `\label{thm:roth}`) of Thomas F. Bloom and Olof Sisask, *"Logarithmic
bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Counting Roth's theorem (`rothCounting`, `roth_nonTrivial_threeAP_of_density_ge`)**: every
  subset $A \subseteq G$ of density $\alpha > 0$ in an odd-order finite abelian group $G$ satisfies
  $T(A) \ge \exp(-C \alpha^{-1} \log(2/\alpha)^7) |A|^2$, and hence contains a non-trivial
  three-term arithmetic progression whenever $\alpha \ge (\log\log |G|)^C / \log |G|$
  ($|G| \ge 16$).
- **Roth's theorem in $\{1, \dots, N\}$ (`rothNumberNat_bound`, `roth_o_one`)**: embedding
  $\{1, \dots, N\} \hookrightarrow \mathbb{Z}/(2N+1)\mathbb{Z}$ yields
  $r_3(N) \ll N (\log\log N)^C / \log N$, hence $r_3(N) \le N / (\log N)^{1 - \varepsilon}$ for
  every $\varepsilon > 0$ and all sufficiently large $N$.

## Main declarations

- `Papers.arxiv_1810_12791.rothCounting`
- `Papers.arxiv_1810_12791.roth_nonTrivial_threeAP_of_density_ge`
- `Papers.arxiv_1810_12791.addRothNumber_Icc_one`
- `Papers.arxiv_1810_12791.rothNumberNat_bound`
- `Papers.arxiv_1810_12791.roth_o_one`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 5, Theorem 5.8 (lines 490–500) and Section 2, Theorem 2.1 (`\label{thm:rothCounting}`,
  lines 173–177): `rothCounting`, `roth_nonTrivial_threeAP_of_density_ge`.
- Section 1, Theorem 1.1 (`\label{thm:roth}`, lines 139–142): `rothNumberNat_bound`, `roth_o_one`.

## Formalization notes

- In Theorem 5.8 (line 492), writing $\log(2 / \alpha)$ rather than $\log(1 / \alpha)$ avoids
  $\log(1 / \alpha) < 1$ when $\alpha > 1/e$ (for instance $\alpha = 2/3$ with
  $A = \{0, 1\} \subset \mathbb{Z}/3\mathbb{Z}$, where $T(A) = 2 < 4 = |A|^2$ and
  $C \alpha^{-1} (\log(1/\alpha))^C < \log 2$ for every $C > 0$, as well as $\log(1/1) = 0$ at
  $\alpha = 1$; see `not_rothCounting_log_one_div_alpha` in `BoundaryCounterexamples.lean`).
- In Theorem 2.1 (`\label{thm:rothCounting}`, line 176), the threshold
  $\alpha \ge (\log\log |G|)^C / \log |G|$ requires the group-size lower bound $16 \le |G|$
  (as witnessed on `ZMod 3` in `BoundaryCounterexamples.lean`).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Counting Roth's Theorem (Theorem 5.8 & Theorem 2.1) -/

section RothCounting

private def topBohrSet (G : Type*) [AddCommGroup G] : BohrSet G where
  freq := ∅
  radius := 2
  radius_nonneg := by norm_num

private lemma topBohrSet_toFinset {G : Type*} [AddCommGroup G] [Fintype G] :
    (topBohrSet G).toFinset = Finset.univ := by
  ext x; simp [topBohrSet]

private lemma topBohrSet_narrow_toFinset {G : Type*} [AddCommGroup G] [Fintype G] (r : ℝ) :
    ((topBohrSet G).narrow r).toFinset = Finset.univ := by
  ext x; simp [topBohrSet]

private lemma topBohrSet_isRegular {G : Type*} [AddCommGroup G] [Fintype G] :
    (topBohrSet G).IsRegular := by
  intro τ _hτ
  rw [topBohrSet_toFinset, topBohrSet_narrow_toFinset]
  have hnn : 0 ≤ 12 * ((topBohrSet G).rk : ℝ) * |τ| * (#(Finset.univ : Finset G) : ℝ) := by
    positivity
  exact ⟨by linarith only [hnn], by linarith only [hnn]⟩

/-- **Theorem 5.8 & Theorem 2.1 (`\label{thm:rothCounting}`, Roth's theorem, counting version)**:
for every finite abelian group $G$ of odd order and every subset $A \subseteq G$ of density
$\alpha > 0$,
$$T(A) \ge \exp(-C \alpha^{-1} \log(2/\alpha)^7) |A|^2.$$ -/
theorem rothCounting :
    ∃ C > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
        ∀ {A : Finset G} {α : ℝ}, 0 < α → α * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        Real.exp (-C * α⁻¹ * Real.log (2 / α) ^ 7) * (#A : ℝ) ^ 2 ≤ threeAPCountSelf A := by
  obtain ⟨C_d, hC_d, c_r, hc_r, C_e, hC_e, C_3, hC_3, hiter⟩ := mainIterator
  let c_r' : ℝ := min (1 / 2) c_r
  have hc_r' : 0 < c_r' := lt_min (by norm_num) hc_r
  let C_D : ℝ := 16 * max 1 (9 * C_d)
  have hC_D : 16 ≤ C_D := by
    have h1 : (1 : ℝ) ≤ max 1 (9 * C_d) := le_max_left 1 _
    dsimp [C_D]; linarith only [h1]
  let C_log : ℝ := 2 * Real.log (2 * C_D) + 6
  have hC_log : 0 < C_log := by
    have h1 : 0 ≤ Real.log (2 * C_D) := Real.log_nonneg (by linarith only [hC_D])
    dsimp [C_log]; linarith only [h1]
  let C_q : ℝ := 4 * Real.log Real.pi + 4 * Real.log (1 / c_r') + C_e + 20 * Real.log C_D + 50
  have hC_q : 0 < C_q := by
    have h1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (one_le_two.trans Real.two_le_pi)
    have h2 : 0 ≤ Real.log (1 / c_r') := by
      refine Real.log_nonneg ((one_le_div hc_r').mpr ?_)
      exact (min_le_left _ _).trans (by norm_num)
    have h3 : 0 ≤ Real.log C_D := Real.log_nonneg (by linarith only [hC_D])
    dsimp [C_q]; linarith only [h1, h2, h3, hC_e]
  have hC_q50 : 50 ≤ C_q := by
    have h1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (one_le_two.trans Real.two_le_pi)
    have h2 : 0 ≤ Real.log (1 / c_r') :=
      Real.log_nonneg ((one_le_div hc_r').mpr ((min_le_left _ _).trans (by norm_num)))
    have h3 : 0 ≤ Real.log C_D := Real.log_nonneg (by linarith only [hC_D])
    dsimp [C_q]; linarith only [h1, h2, h3, hC_e]
  let C_final : ℝ := 16 * C_3 * C_D * C_log + 60 * C_D * C_q
  refine ⟨C_final, by positivity, ?_⟩
  intro G _ _ hodd A₀ α₀ hα₀ hA₀
  classical
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Odd.pos hodd)
  have hA₀_pos : (0 : ℝ) < (#A₀ : ℝ) := lt_of_lt_of_le (by positivity) hA₀
  have hα₀1 : α₀ ≤ 1 := by
    have hcard : (#A₀ : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ A₀)
    nlinarith only [hA₀, hcard, hGpos]
  let L : ℝ := Real.log (2 / α₀)
  have hL_ge : 1 / 2 ≤ L :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα₀).mpr (by linarith only [hα₀1])))
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hinv_ge1 : 1 ≤ α₀⁻¹ := (one_le_inv₀ hα₀).mpr hα₀1
  let D_top : ℝ := C_D * α₀⁻¹ * L ^ 4
  have hD_top_ge1 : 1 ≤ D_top := by
    have hL2 : (1 / 4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
    have hL4 : (1 / 16 : ℝ) ≤ L ^ 4 := by nlinarith only [hL2]
    dsimp [D_top]
    calc (1 : ℝ) = 16 * 1 * (1 / 16) := by norm_num
      _ ≤ C_D * α₀⁻¹ * L ^ 4 := by gcongr
  let q : ℝ := c_r' * α₀ ^ (C_e * L) / D_top ^ 5
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by positivity)]
    have h1 : c_r' ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have h2 : α₀ ^ (C_e * L) ≤ 1 := Real.rpow_le_one hα₀.le hα₀1 (by positivity)
    have h3 : 1 ≤ D_top ^ 5 := one_le_pow₀ hD_top_ge1
    calc c_r' * α₀ ^ (C_e * L) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hα₀.le _) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ D_top ^ 5 := h3
  let K : ℕ := 9 * ⌈L⌉₊
  have hK_le : (K : ℝ) ≤ 27 * L := by
    have hceil : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    have hcast : (K : ℝ) = 9 * (⌈L⌉₊ : ℝ) := by dsimp [K]; push_cast; ring
    linarith only [hceil, hcast, hL_ge]
  have h98_K : 2 / α₀ < (9 / 8 : ℝ) ^ K := by
    have h9 : Real.exp 1 < (9 / 8 : ℝ) ^ (9 : ℕ) := by
      have hexp := Real.exp_one_lt_d9
      norm_num at hexp ⊢
      linarith only [hexp]
    have hpow : Real.exp (⌈L⌉₊ : ℝ) < (9 / 8 : ℝ) ^ K := by
      have h1 : (Real.exp 1) ^ ⌈L⌉₊ < ((9 / 8 : ℝ) ^ (9 : ℕ)) ^ ⌈L⌉₊ :=
        pow_lt_pow_left₀ h9 (Real.exp_nonneg 1) (Nat.ceil_pos.mpr hL_pos).ne'
      rw [← Real.exp_nat_mul, mul_one] at h1
      simpa [K, pow_mul] using h1
    have hexp_ge : 2 / α₀ ≤ Real.exp (⌈L⌉₊ : ℝ) := by
      have h1 : Real.exp L ≤ Real.exp (⌈L⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil L)
      rwa [Real.exp_log (by positivity)] at h1
    exact hexp_ge.trans_lt hpow
  suffices hind : ∀ (fuel i : ℕ), i + fuel = K →
      ∀ (B : BohrSet G), B.IsRegular → 0 < B.radius → B.radius ≤ 2 →
      ∀ (A : Finset G), A ⊆ B.toFinset → threeAPCountSelf A ≤ threeAPCountSelf A₀ →
      ∀ (α : ℝ), (9 / 8 : ℝ) ^ i * α₀ ≤ α → α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
      (B.rk : ℝ) ≤ (9 * C_d) * α₀⁻¹ * L ^ 4 * (1 - (8 / 9 : ℝ) ^ i) →
      2 * q ^ i ≤ B.radius →
      Real.exp (-C_final * α₀⁻¹ * L ^ 7) * (#A₀ : ℝ) ^ 2 ≤ threeAPCountSelf A₀ by
    exact hind K 0 (zero_add K) (topBohrSet G) topBohrSet_isRegular
      (by dsimp [topBohrSet]; norm_num) (by dsimp [topBohrSet]; norm_num)
      A₀ (by simp [topBohrSet_toFinset]) le_rfl α₀ (by simp)
      (by simpa [topBohrSet_toFinset] using hA₀) (by simp [topBohrSet, BohrSet.rk_def])
      (by simp [topBohrSet])
  intro fuel
  induction fuel with
  | zero =>
    intro i hik B _ _ _ A hAB _ α hα_step hA _ _
    have hiK : i = K := by omega
    subst hiK
    have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
    have hα_le1 : α ≤ 1 := by
      have hcard : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
      nlinarith only [hA, hcard, hBpos]
    have h2_lt : 2 < (9 / 8 : ℝ) ^ K * α₀ := by
      have h := mul_lt_mul_of_pos_right h98_K hα₀
      rwa [div_mul_cancel₀ _ hα₀.ne'] at h
    linarith only [h2_lt, hα_step, hα_le1]
  | succ fuel ih =>
    intro i hik B hB hρ0 hρ2 A hAB h3ap_A α hα_step hA hrk hrad
    have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
    have hα_ge_α₀ : α₀ ≤ α := by
      have h1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith only [h1, hα₀, hα_step]
    have hα_pos : 0 < α := lt_of_lt_of_le hα₀ hα_ge_α₀
    have hα_le1 : α ≤ 1 := by
      have hcard : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
      nlinarith only [hA, hcard, hBpos]
    have hrk_le_Dtop : max 1 (B.rk : ℝ) ≤ D_top := by
      have h89_nn : 0 ≤ (8 / 9 : ℝ) ^ i := by positivity
      have hrk1 : (B.rk : ℝ) ≤ max 1 (9 * C_d) * α₀⁻¹ * L ^ 4 := by
        calc (B.rk : ℝ) ≤ (9 * C_d) * α₀⁻¹ * L ^ 4 * (1 - (8 / 9 : ℝ) ^ i) := hrk
          _ ≤ (9 * C_d) * α₀⁻¹ * L ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (by linarith only [h89_nn]) (by positivity)
          _ = (9 * C_d) * α₀⁻¹ * L ^ 4 := mul_one _
          _ ≤ max 1 (9 * C_d) * α₀⁻¹ * L ^ 4 := by
              have hle : 9 * C_d ≤ max 1 (9 * C_d) := le_max_right 1 _
              gcongr
      refine max_le hD_top_ge1 ?_
      have h16 : max 1 (9 * C_d) ≤ C_D := by
        have h1 : 1 ≤ max 1 (9 * C_d) := le_max_left 1 _
        dsimp [C_D]; linarith only [h1]
      calc (B.rk : ℝ) ≤ max 1 (9 * C_d) * α₀⁻¹ * L ^ 4 := hrk1
        _ ≤ C_D * α₀⁻¹ * L ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 (by positivity))
              (pow_nonneg hL_pos.le 4)
        _ = D_top := rfl
    rcases hiter hodd hB hρ0 hAB hα_pos hA with
      h3ap_term | ⟨T, _, hT_sub, hT_rad_B, hT_reg, hT_rad0, hT_rk, hT_rad_ge, hT_inc⟩
    · refine le_trans ?_ (h3ap_term.trans h3ap_A)
      have hi_le_K : i ≤ K := by omega
      have hB_card : (q ^ K / Real.pi) ^ D_top * (Fintype.card G : ℝ) ≤ (#B.toFinset : ℝ) := by
        have hvol := B.card_ge_radius_div_two_pi_pow hρ2
        have hbase_le1 : q ^ K / Real.pi ≤ 1 := by
          rw [div_le_one Real.pi_pos]
          have hqK : q ^ K ≤ 1 := pow_le_one₀ hq_pos.le hq_le1
          exact hqK.trans (one_le_two.trans Real.two_le_pi)
        have hbase_le : q ^ K / Real.pi ≤ B.radius / (2 * Real.pi) := by
          have hqK : q ^ K ≤ q ^ i := pow_le_pow_of_le_one hq_pos.le hq_le1 hi_le_K
          rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
          calc q ^ K * (2 * Real.pi) = (2 * q ^ K) * Real.pi := by ring
            _ ≤ (2 * q ^ i) * Real.pi :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqK zero_le_two)
                  Real.pi_pos.le
            _ ≤ B.radius * Real.pi := mul_le_mul_of_nonneg_right hrad Real.pi_pos.le
        have hrpow : (q ^ K / Real.pi) ^ D_top ≤ (B.radius / (2 * Real.pi)) ^ (B.rk : ℝ) := by
          have hbase_pos : 0 < q ^ K / Real.pi := div_pos (pow_pos hq_pos K) Real.pi_pos
          refine (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1
            ((le_max_right 1 _).trans hrk_le_Dtop)).trans ?_
          exact Real.rpow_le_rpow hbase_pos.le hbase_le (Nat.cast_nonneg _)
        rw [Real.rpow_natCast] at hrpow
        exact (mul_le_mul_of_nonneg_right hrpow hGpos.le).trans hvol
      have hA_card : α₀ * (q ^ K / Real.pi) ^ D_top * (#A₀ : ℝ) ≤ (#A : ℝ) := by
        calc α₀ * (q ^ K / Real.pi) ^ D_top * (#A₀ : ℝ)
            ≤ α₀ * (q ^ K / Real.pi) ^ D_top * (Fintype.card G : ℝ) := by
              gcongr; exact Nat.cast_le.mpr (Finset.card_le_univ A₀)
          _ = α₀ * ((q ^ K / Real.pi) ^ D_top * (Fintype.card G : ℝ)) := by ring
          _ ≤ α₀ * (#B.toFinset : ℝ) := mul_le_mul_of_nonneg_left hB_card hα₀.le
          _ ≤ α * (#B.toFinset : ℝ) := mul_le_mul_of_nonneg_right hα_ge_α₀ hBpos.le
          _ ≤ (#A : ℝ) := hA
      have hlog_iter : Real.log (2 * max 1 (B.rk : ℝ) / α) ≤ C_log * L := by
        have h1 : 2 * max 1 (B.rk : ℝ) / α ≤ 2 * C_D * (2 / α₀) ^ 6 := by
          have hL_le : L ≤ 2 / α₀ :=
            (Real.log_le_sub_one_of_pos (div_pos zero_lt_two hα₀)).trans (by norm_num)
          have hL4 : L ^ 4 ≤ (2 / α₀) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_le 4
          have h12 : (1 : ℝ) / α₀ ≤ 2 / α₀ :=
            div_le_div_of_nonneg_right one_le_two hα₀.le
          have hinv_sq : (1 / α₀) ^ 2 ≤ (2 / α₀) ^ 2 := pow_le_pow_left₀ (by positivity) h12 2
          calc 2 * max 1 (B.rk : ℝ) / α ≤ 2 * D_top / α₀ := by gcongr
            _ = 2 * C_D * (1 / α₀) ^ 2 * L ^ 4 := by dsimp [D_top]; ring
            _ ≤ 2 * C_D * (2 / α₀) ^ 2 * (2 / α₀) ^ 4 := by gcongr
            _ = 2 * C_D * (2 / α₀) ^ 6 := by ring
        have hCD_log : 0 ≤ Real.log (2 * C_D) := Real.log_nonneg (by linarith only [hC_D])
        have h2L : 0 ≤ 2 * L - 1 := by linarith only [hL_ge]
        calc Real.log (2 * max 1 (B.rk : ℝ) / α)
            ≤ Real.log (2 * C_D * (2 / α₀) ^ 6) := Real.log_le_log (by positivity) h1
          _ = Real.log (2 * C_D) + 6 * L := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
              dsimp [L]
          _ ≤ (2 * Real.log (2 * C_D) + 6) * L := by nlinarith only [hCD_log, h2L]
      have hlogα₀ : Real.log α₀⁻¹ ≤ L := by
        dsimp [L]
        rw [Real.log_inv, Real.log_div two_ne_zero hα₀.ne']
        linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hlog_q : Real.log (Real.pi / q) ≤ C_q * L ^ 2 := by
        have heq : Real.pi / q =
            Real.pi * (1 / c_r') * (α₀⁻¹) ^ (C_e * L) * D_top ^ 5 := by
          dsimp [q]; rw [Real.inv_rpow hα₀.le]; field_simp
        rw [heq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by positivity), Real.log_pow]
        have hlogD : Real.log D_top ≤ Real.log C_D + 5 * L := by
          have hL_le : L ≤ 2 / α₀ :=
            (Real.log_le_sub_one_of_pos (div_pos zero_lt_two hα₀)).trans (by norm_num)
          have hL4 : L ^ 4 ≤ (2 / α₀) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_le 4
          have h12 : (1 : ℝ) / α₀ ≤ 2 / α₀ :=
            div_le_div_of_nonneg_right one_le_two hα₀.le
          have hD_le : D_top ≤ C_D * (2 / α₀) ^ 5 := by
            dsimp [D_top]
            calc C_D * α₀⁻¹ * L ^ 4 = C_D * (1 / α₀) * L ^ 4 := by ring
              _ ≤ C_D * (2 / α₀) * (2 / α₀) ^ 4 := by gcongr
              _ = C_D * (2 / α₀) ^ 5 := by ring
          calc Real.log D_top ≤ Real.log (C_D * (2 / α₀) ^ 5) :=
                Real.log_le_log (by positivity) hD_le
            _ = Real.log C_D + 5 * L := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
                dsimp [L]
        have hL2 : (1 / 4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
        have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (one_le_two.trans Real.two_le_pi)
        have hcr : 0 ≤ Real.log (1 / c_r') :=
          Real.log_nonneg ((one_le_div hc_r').mpr ((min_le_left _ _).trans (by norm_num)))
        have hCD_log : 0 ≤ Real.log C_D := Real.log_nonneg (by linarith only [hC_D])
        have hCe_diff : 0 ≤ C_e * L * (L - Real.log α₀⁻¹) :=
          mul_nonneg (mul_nonneg hC_e.le hL_pos.le) (sub_nonneg.mpr hlogα₀)
        have h4L2 : 0 ≤ 4 * L ^ 2 - 1 := by linarith only [hL2]
        have h2L : 0 ≤ 2 * L - 1 := by linarith only [hL_ge]
        have hp1 : Real.log Real.pi ≤ 4 * Real.log Real.pi * L ^ 2 := by
          nlinarith only [h4L2, hpi]
        have hp2 : Real.log (1 / c_r') ≤ 4 * Real.log (1 / c_r') * L ^ 2 := by
          nlinarith only [h4L2, hcr]
        have hp3 : C_e * L * Real.log α₀⁻¹ ≤ C_e * L ^ 2 := by nlinarith only [hCe_diff]
        have hp4 : 5 * Real.log C_D ≤ 20 * Real.log C_D * L ^ 2 := by
          nlinarith only [h4L2, hCD_log]
        have hp5 : 25 * L ≤ 50 * L ^ 2 := by nlinarith only [h2L, hL_pos]
        dsimp [C_q]
        linarith only [hp1, hp2, hp3, hp4, hp5, hlogD]
      have htot_exp : Real.exp (-C_final * α₀⁻¹ * L ^ 7) ≤
          Real.exp (-C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)) *
            (α₀ * (q ^ K / Real.pi) ^ D_top) ^ 2 := by
        have hpow_rw : (α₀ * (q ^ K / Real.pi) ^ D_top) ^ 2 =
            Real.exp (-(2 * Real.log α₀⁻¹ +
              2 * D_top * (Real.log Real.pi + (K : ℝ) * Real.log (1 / q)))) := by
          have hα₀_sq : α₀ ^ 2 = Real.exp (-(2 * Real.log α₀⁻¹)) := by
            conv_lhs => rw [← Real.exp_log hα₀]
            rw [← Real.exp_nat_mul, Real.log_inv]
            congr 1; norm_num
          have hq_sq : ((q ^ K / Real.pi) ^ D_top) ^ 2 =
              Real.exp (-(2 * D_top * (Real.log Real.pi + (K : ℝ) * Real.log (1 / q)))) := by
            rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
              Real.rpow_def_of_pos (by positivity)]
            congr 1
            have hlog_inv : Real.log (q ^ K / Real.pi) =
                -(Real.log Real.pi + (K : ℝ) * Real.log (1 / q)) := by
              rw [Real.log_div (by positivity) Real.pi_pos.ne', Real.log_pow, one_div,
                Real.log_inv]
              ring
            rw [hlog_inv]; ring
          rw [mul_pow, hα₀_sq, hq_sq, ← Real.exp_add]
          congr 1; ring
        rw [hpow_rw, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hq_inv : Real.log Real.pi + (K : ℝ) * Real.log (1 / q) ≤ 29 * C_q * L ^ 3 := by
          have h1pi : (1 : ℝ) ≤ Real.pi := one_le_two.trans Real.two_le_pi
          have h1q : Real.log (1 / q) ≤ Real.log (Real.pi / q) :=
            Real.log_le_log (div_pos one_pos hq_pos)
              (div_le_div_of_nonneg_right h1pi hq_pos.le)
          have h1q_nn : 0 ≤ Real.log (1 / q) :=
            Real.log_nonneg ((one_le_div hq_pos).mpr hq_le1)
          have hpi_le : Real.log Real.pi ≤ Real.log (Real.pi / q) :=
            Real.log_le_log Real.pi_pos ((le_div_iff₀ hq_pos).mpr
              (mul_le_of_le_one_right Real.pi_pos.le hq_le1))
          have hCqL2_nn : 0 ≤ C_q * L ^ 2 * (2 * L - 1) :=
            mul_nonneg (mul_nonneg hC_q.le (sq_nonneg L)) (by linarith only [hL_ge])
          calc Real.log Real.pi + (K : ℝ) * Real.log (1 / q)
              ≤ Real.log (Real.pi / q) + (27 * L) * Real.log (Real.pi / q) :=
                add_le_add hpi_le
                  (mul_le_mul hK_le h1q h1q_nn (by linarith only [hL_pos]))
            _ ≤ C_q * L ^ 2 + 27 * L * (C_q * L ^ 2) :=
                add_le_add hlog_q (mul_le_mul_of_nonneg_left hlog_q (by linarith only [hL_pos]))
            _ ≤ 29 * C_q * L ^ 3 := by linarith only [hCqL2_nn]
        have hterm1 : C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α) ≤
            16 * C_3 * C_D * C_log * α₀⁻¹ * L ^ 7 := by
          have hL2 : 1 ≤ 4 * L ^ 2 := by nlinarith only [hL_ge]
          have hL5_nn : 0 ≤ C_3 * C_D * C_log * α₀⁻¹ * L ^ 5 := by positivity
          have hdiff : C_3 * C_D * C_log * α₀⁻¹ * L ^ 5 ≤
              16 * C_3 * C_D * C_log * α₀⁻¹ * L ^ 7 := by
            have h16 : (1 : ℝ) ≤ 16 * L ^ 2 := by linarith only [hL2, sq_nonneg L]
            calc C_3 * C_D * C_log * α₀⁻¹ * L ^ 5
                = (C_3 * C_D * C_log * α₀⁻¹ * L ^ 5) * 1 := (mul_one _).symm
              _ ≤ (C_3 * C_D * C_log * α₀⁻¹ * L ^ 5) * (16 * L ^ 2) :=
                  mul_le_mul_of_nonneg_left h16 hL5_nn
              _ = 16 * C_3 * C_D * C_log * α₀⁻¹ * L ^ 7 := by ring
          have hlog2d_nn : 0 ≤ Real.log (2 * max 1 (B.rk : ℝ) / α) := by
            refine Real.log_nonneg ((one_le_div hα_pos).mpr ?_)
            have hd1 : (1 : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_left 1 _
            nlinarith only [hα_le1, hd1]
          calc C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)
              ≤ C_3 * D_top * (C_log * L) := by gcongr
            _ = C_3 * C_D * C_log * α₀⁻¹ * L ^ 5 := by dsimp [D_top]; ring
            _ ≤ 16 * C_3 * C_D * C_log * α₀⁻¹ * L ^ 7 := hdiff
        have hterm2 : 2 * D_top * (Real.log Real.pi + (K : ℝ) * Real.log (1 / q)) ≤
            58 * C_D * C_q * α₀⁻¹ * L ^ 7 := by
          calc 2 * D_top * (Real.log Real.pi + (K : ℝ) * Real.log (1 / q))
              ≤ 2 * D_top * (29 * C_q * L ^ 3) := by gcongr
            _ = 58 * C_D * C_q * α₀⁻¹ * L ^ 7 := by dsimp [D_top]; ring
        have hterm3 : 2 * Real.log α₀⁻¹ ≤ 2 * C_D * C_q * α₀⁻¹ * L ^ 7 := by
          have h128 : L ≤ 64 * L ^ 7 := by
            have h6 : (1 : ℝ) ≤ 64 * L ^ 6 := by
              have h1 : (1 : ℝ) ≤ 2 * L := by linarith only [hL_ge]
              have hpow : (1 : ℝ) ^ (6 : ℕ) ≤ (2 * L) ^ (6 : ℕ) :=
                pow_le_pow_left₀ zero_le_one h1 6
              linarith only [hpow]
            calc L = L * 1 := (mul_one L).symm
              _ ≤ L * (64 * L ^ 6) := mul_le_mul_of_nonneg_left h6 hL_pos.le
              _ = 64 * L ^ 7 := by ring
          have h800 : 128 ≤ 2 * C_D * C_q * α₀⁻¹ := by
            have hCDq : 800 ≤ C_D * C_q := by nlinarith only [hC_D, hC_q50]
            calc (128 : ℝ) ≤ 2 * 800 * 1 := by norm_num
              _ ≤ 2 * (C_D * C_q) * α₀⁻¹ := by gcongr
              _ = 2 * C_D * C_q * α₀⁻¹ := by ring
          calc 2 * Real.log α₀⁻¹ ≤ 2 * L := by linarith only [hlogα₀]
            _ ≤ 128 * L ^ 7 := by linarith only [h128]
            _ ≤ (2 * C_D * C_q * α₀⁻¹) * L ^ 7 :=
                mul_le_mul_of_nonneg_right h800 (pow_nonneg hL_pos.le 7)
            _ = 2 * C_D * C_q * α₀⁻¹ * L ^ 7 := by ring
        dsimp [C_final]; linarith only [hterm1, hterm2, hterm3]
      calc Real.exp (-C_final * α₀⁻¹ * L ^ 7) * (#A₀ : ℝ) ^ 2
          ≤ Real.exp (-C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)) *
              (α₀ * (q ^ K / Real.pi) ^ D_top) ^ 2 * (#A₀ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right htot_exp (sq_nonneg _)
        _ = Real.exp (-C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)) *
              (α₀ * (q ^ K / Real.pi) ^ D_top * (#A₀ : ℝ)) ^ 2 := by ring
        _ ≤ Real.exp (-C_3 * max 1 (B.rk : ℝ) * Real.log (2 * max 1 (B.rk : ℝ) / α)) *
              (#A : ℝ) ^ 2 := by gcongr
    · obtain ⟨x, hx_sup⟩ := exists_finSupNorm_attained
        (addConv (indFn A) (normMeasFn T.toFinset))
        (addConv_nonneg (indFn_nonneg _) (normMeasFn_nonneg _))
      let A' : Finset G := (A.image (· + (-x))) ∩ T.toFinset
      have h3ap_A' : threeAPCountSelf A' ≤ threeAPCountSelf A₀ :=
        ((threeAPCountSelf_mono Finset.inter_subset_left).trans_eq
          (threeAPCountSelf_translate (-x) A)).trans h3ap_A
      have hA'_dens : ((9 / 8) * α) * (#T.toFinset : ℝ) ≤ (#A' : ℝ) := by
        rw [card_sub_inter_eq_card_mul_addConv A T.toFinset T.neg_toFinset x]
        calc ((9 / 8) * α) * (#T.toFinset : ℝ) = (#T.toFinset : ℝ) * ((9 / 8) * α) := by ring
          _ ≤ (#T.toFinset : ℝ) * addConv (indFn A) (normMeasFn T.toFinset) x :=
              mul_le_mul_of_nonneg_left (hT_inc.trans hx_sup) (Nat.cast_nonneg _)
      have hα'_step : (9 / 8 : ℝ) ^ (i + 1) * α₀ ≤ (9 / 8) * α := by
        rw [pow_succ]; nlinarith only [hα_step]
      have hT_rk' : (T.rk : ℝ) ≤ (9 * C_d) * α₀⁻¹ * L ^ 4 * (1 - (8 / 9 : ℝ) ^ (i + 1)) := by
        have hα_inv : α⁻¹ ≤ (8 / 9 : ℝ) ^ i * α₀⁻¹ := by
          have hprod : ((9 / 8 : ℝ) ^ i * α₀) * ((8 / 9 : ℝ) ^ i * α₀⁻¹) = 1 := by
            calc ((9 / 8 : ℝ) ^ i * α₀) * ((8 / 9 : ℝ) ^ i * α₀⁻¹)
                = ((9 / 8 : ℝ) * (8 / 9 : ℝ)) ^ i * (α₀ * α₀⁻¹) := by rw [mul_pow]; ring
              _ = 1 * 1 := by norm_num [mul_inv_cancel₀ hα₀.ne']
              _ = 1 := one_mul 1
          have h1 : α⁻¹ ≤ ((9 / 8 : ℝ) ^ i * α₀)⁻¹ := inv_anti₀ (by positivity) hα_step
          rwa [inv_eq_of_mul_eq_one_right hprod] at h1
        have hlog_le : Real.log (2 / α) ≤ L :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_two hα₀ hα_ge_α₀)
        have hlog2α_nn : 0 ≤ Real.log (2 / α) :=
          Real.log_nonneg ((one_le_div hα_pos).mpr (by linarith only [hα_le1]))
        have hstep_term : C_d * α⁻¹ * Real.log (2 / α) ^ 4 ≤
            (9 * C_d) * α₀⁻¹ * L ^ 4 * ((1 / 9 : ℝ) * (8 / 9 : ℝ) ^ i) := by
          calc C_d * α⁻¹ * Real.log (2 / α) ^ 4
              ≤ C_d * ((8 / 9 : ℝ) ^ i * α₀⁻¹) * L ^ 4 := by gcongr
            _ = (9 * C_d) * α₀⁻¹ * L ^ 4 * ((1 / 9 : ℝ) * (8 / 9 : ℝ) ^ i) := by ring
        calc (T.rk : ℝ) ≤ (B.rk : ℝ) + C_d * α⁻¹ * Real.log (2 / α) ^ 4 := hT_rk
          _ ≤ (9 * C_d) * α₀⁻¹ * L ^ 4 * (1 - (8 / 9 : ℝ) ^ i) +
                (9 * C_d) * α₀⁻¹ * L ^ 4 * ((1 / 9 : ℝ) * (8 / 9 : ℝ) ^ i) :=
              add_le_add hrk hstep_term
          _ = (9 * C_d) * α₀⁻¹ * L ^ 4 * (1 - (8 / 9 : ℝ) ^ (i + 1)) := by
              rw [pow_succ]; ring
      have hT_rad' : 2 * q ^ (i + 1) ≤ T.radius := by
        have hmin_eq : min B.radius 2 = B.radius := min_eq_left hρ2
        have hα_pow_ge : α₀ ^ (C_e * L) ≤ α ^ (C_e * Real.log (2 / α)) := by
          have hlog_le : Real.log (2 / α) ≤ L :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_two hα₀ hα_ge_α₀)
          calc α₀ ^ (C_e * L) ≤ α ^ (C_e * L) :=
                Real.rpow_le_rpow hα₀.le hα_ge_α₀ (by positivity)
            _ ≤ α ^ (C_e * Real.log (2 / α)) :=
                Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1
                  (mul_le_mul_of_nonneg_left hlog_le hC_e.le)
        calc 2 * q ^ (i + 1) = q * (2 * q ^ i) := by rw [pow_succ]; ring
          _ ≤ q * B.radius := mul_le_mul_of_nonneg_left hrad hq_pos.le
          _ = c_r' * B.radius * α₀ ^ (C_e * L) / D_top ^ 5 := by dsimp [q]; ring
          _ ≤ c_r * min B.radius 2 * α ^ (C_e * Real.log (2 / α)) / (max 1 (B.rk : ℝ)) ^ 5 := by
              rw [hmin_eq]
              have hcr : c_r' ≤ c_r := min_le_right _ _
              gcongr
          _ ≤ T.radius := hT_rad_ge
      exact ih (i + 1) (by omega) T hT_reg hT_rad0 (hT_rad_B.trans hρ2)
        A' Finset.inter_subset_right h3ap_A' ((9 / 8) * α) hα'_step hA'_dens hT_rk' hT_rad'

private lemma one_lt_log_log_sixteen : 1 < Real.log (Real.log 16) := by
  have hexp_lt : Real.exp 1 < Real.log 16 := by
    have h16 : Real.exp (Real.exp 1) < (16 : ℝ) := by
      have hexp1 : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (Real.exp 1) < Real.exp (11 / 4 : ℝ) := Real.exp_lt_exp.mpr hexp1
        _ = (Real.exp (11 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.exp_mul]; norm_num
        _ < ((16 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            have h11 : Real.exp (11 : ℝ) < (16 : ℝ) ^ (4 : ℝ) := by
              have hexp1_ub : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
              have hpow11 : Real.exp (11 : ℝ) = (Real.exp 1) ^ (11 : ℕ) := by
                rw [← Real.exp_nat_mul]; ring_nf
              rw [hpow11, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              have h1 : (Real.exp 1) ^ (11 : ℕ) < (27183 / 10000 : ℝ) ^ (11 : ℕ) :=
                pow_lt_pow_left₀ hexp1_ub (Real.exp_nonneg 1) (by norm_num)
              have h2 : (27183 / 10000 : ℝ) ^ (11 : ℕ) < (16 : ℝ) ^ (4 : ℕ) := by norm_num
              exact h1.trans h2
            exact Real.rpow_lt_rpow (Real.exp_nonneg _) h11 (by norm_num)
        _ = 16 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h16
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt

/-- **Theorem 2.1 (second statement, `\label{thm:rothCounting}`)**: if $G$ is a finite abelian
group of odd order $|G| \ge 16$ and $A \subseteq G$ has density
$\alpha \ge (\log\log |G|)^C / \log |G|$, then $A$ contains a non-trivial three-term arithmetic
progression. -/
theorem roth_nonTrivial_threeAP_of_density_ge :
    ∃ C > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
        16 ≤ Fintype.card G → ∀ {A : Finset G},
        (Real.log (Real.log (Fintype.card G : ℝ))) ^ C / Real.log (Fintype.card G : ℝ) ≤
          (#A : ℝ) / (Fintype.card G : ℝ) →
        ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + z = (2 : ℕ) • y ∧ ¬(x = y ∧ y = z) := by
  obtain ⟨C₀, hC₀, hcount⟩ := rothCounting
  let N₀ : ℕ := max 16 ⌈Real.exp (Real.exp (256 * C₀ + 2))⌉₊
  have hloglog16_gt1 : 1 < Real.log (Real.log 16) := one_lt_log_log_sixteen
  have hlog3_16_pos : 0 < Real.log (Real.log (Real.log 16)) := Real.log_pos hloglog16_gt1
  let C : ℝ := max 8 (Real.log (Real.log (N₀ : ℝ)) / Real.log (Real.log (Real.log 16)) + 1)
  have hC8 : 8 ≤ C := le_max_left 8 _
  refine ⟨C, by linarith only [hC8], ?_⟩
  intro G _ _ hodd hG16 A hdens
  have hG_r : (16 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hG16
  have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hlogG_ge : 2 ≤ Real.log (Fintype.card G : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (Fintype.card G : ℝ) :=
      (by norm_num : (2 : ℝ) ^ (4 : ℕ) = 16).trans_le hG_r
    have hl := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith only [hl, Real.log_two_gt_d9]
  have hloglog_gt1 : 1 < Real.log (Real.log (Fintype.card G : ℝ)) :=
    hloglog16_gt1.trans_le (Real.log_le_log hlog16_pos (Real.log_le_log (by norm_num) hG_r))
  have hloglog_pos : 0 < Real.log (Real.log (Fintype.card G : ℝ)) := by linarith only [hloglog_gt1]
  by_cases hG_small : Fintype.card G ≤ N₀
  · exfalso
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
    have h1 : (#A : ℝ) / (Fintype.card G : ℝ) ≤ 1 :=
      (div_le_one hGpos).mpr (Nat.cast_le.mpr (Finset.card_le_univ A))
    have hlogG_le : Real.log (Fintype.card G : ℝ) ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log hGpos (Nat.cast_le.mpr hG_small)
    have hN₀_pos : 0 < Real.log (N₀ : ℝ) := by
      have hN16 : (16 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_max_left 16 _)
      linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 16) hN16, hlog16_pos]
    have hC_ge : Real.log (Real.log (N₀ : ℝ)) / Real.log (Real.log (Real.log 16)) + 1 ≤ C :=
      le_max_right _ _
    have hpow16 : Real.log (N₀ : ℝ) < (Real.log (Real.log 16)) ^ C := by
      rw [Real.rpow_def_of_pos (by linarith only [hloglog16_gt1])]
      have harg : Real.log (Real.log (N₀ : ℝ)) < Real.log (Real.log (Real.log 16)) * C := by
        have hlin := (div_lt_iff₀ hlog3_16_pos).mp (by
          linarith only [hC_ge] :
            Real.log (Real.log (N₀ : ℝ)) / Real.log (Real.log (Real.log 16)) < C)
        linarith only [hlin]
      exact (Real.exp_log hN₀_pos).symm.trans_lt (Real.exp_lt_exp.mpr harg)
    have hpow_mono : (Real.log (Real.log 16)) ^ C ≤
        (Real.log (Real.log (Fintype.card G : ℝ))) ^ C :=
      Real.rpow_le_rpow (by linarith only [hloglog16_gt1])
        (Real.log_le_log hlog16_pos (Real.log_le_log (by norm_num) hG_r))
        (by linarith only [hC8])
    have hgt1 : 1 <
        (Real.log (Real.log (Fintype.card G : ℝ))) ^ C / Real.log (Fintype.card G : ℝ) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith only [hlogG_le, hpow16, hpow_mono])
    linarith only [h1, hdens, hgt1]
  · push Not at hG_small
    by_contra! hfree
    have h3ap_eq : threeAPCountSelf A = (#A : ℝ) := by
      classical
      simp only [threeAPCountSelf_def, threeAPCount_def]
      have hinner :
          ∀ x ∈ A, (∑ y ∈ A, ∑ z ∈ A, if x + z = (2 : ℕ) • y then (1 : ℝ) else 0) = 1 := by
        intro x hx
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp [two_nsmul]
          · intro z hz hzx
            refine ite_eq_right_iff.mpr fun h ↦ False.elim (hzx ?_)
            exact (hfree x hx x hx z hz h).2.symm
          · intro h; exact absurd hx h
        · intro y hy hyx
          refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hyx ?_)
          exact (hfree x hx y hy z hz h).1.symm
        · intro h; exact absurd hx h
      calc ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (if x + z = (2 : ℕ) • y then (1 : ℝ) else 0)
          = ∑ _x ∈ A, (1 : ℝ) := Finset.sum_congr rfl hinner
        _ = (#A : ℝ) := by simp
    let α : ℝ := (#A : ℝ) / (Fintype.card G : ℝ)
    have hα_low : (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 / Real.log (Fintype.card G : ℝ) ≤
        α := by
      have hpow8_le_C : (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 ≤
          (Real.log (Real.log (Fintype.card G : ℝ))) ^ C := by
        rw [← Real.rpow_natCast (Real.log (Real.log (Fintype.card G : ℝ))) 8]
        exact Real.rpow_le_rpow_of_exponent_le hloglog_gt1.le (by exact_mod_cast hC8)
      exact (div_le_div_of_nonneg_right hpow8_le_C (by positivity)).trans hdens
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_low
    have hα_le1 : α ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Finset.card_le_univ A))
    have hA_eq : α * (Fintype.card G : ℝ) = (#A : ℝ) := div_mul_cancel₀ _ (by positivity)
    have hcnt := hcount hodd hα_pos hA_eq.le
    rw [h3ap_eq, ← hA_eq] at hcnt
    have hApos : 0 < α * (Fintype.card G : ℝ) := by positivity
    have hexp_le : α * (Fintype.card G : ℝ) ≤ Real.exp (C₀ * α⁻¹ * Real.log (2 / α) ^ 7) := by
      have h1 := mul_le_mul_of_nonneg_left hcnt (Real.exp_nonneg (C₀ * α⁻¹ * Real.log (2 / α) ^ 7))
      have hzero : C₀ * α⁻¹ * Real.log (2 / α) ^ 7 + -C₀ * α⁻¹ * Real.log (2 / α) ^ 7 = 0 := by
        ring
      rw [← mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, one_mul, sq] at h1
      exact (le_of_mul_le_mul_right h1 hApos)
    have hlog_ub : Real.log (α * (Fintype.card G : ℝ)) ≤ C₀ * α⁻¹ * Real.log (2 / α) ^ 7 := by
      rw [← Real.log_exp (C₀ * α⁻¹ * Real.log (2 / α) ^ 7)]
      exact Real.log_le_log hApos hexp_le
    have hlogG_big : 256 * C₀ + 2 < Real.log (Real.log (Fintype.card G : ℝ)) := by
      have hN₀ : Real.exp (Real.exp (256 * C₀ + 2)) ≤
          (⌈Real.exp (Real.exp (256 * C₀ + 2))⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : Real.exp (Real.exp (256 * C₀ + 2)) < (Fintype.card G : ℝ) :=
        lt_of_le_of_lt (hN₀.trans (Nat.cast_le.mpr (le_max_right 16 _))) (Nat.cast_lt.mpr hG_small)
      have h1 := Real.log_lt_log (Real.exp_pos _) hlt
      rw [Real.log_exp] at h1
      have h2 := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hG_ge_256 : (256 : ℝ) ≤ (Fintype.card G : ℝ) := by
      have hexp1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hexp2 : (6 : ℝ) < Real.exp 2 := by
        have h1 : (2718 / 1000 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (2 : ℕ) :=
          pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h1
        norm_num at h1
        linarith only [h1]
      have hexp6 : (256 : ℝ) < Real.exp 6 := by
        have h1 : (2718 / 1000 : ℝ) ^ (6 : ℕ) < (Real.exp 1) ^ (6 : ℕ) :=
          pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h1
        norm_num at h1
        linarith only [h1]
      have hlogG_gt6 : (6 : ℝ) < Real.log (Fintype.card G : ℝ) := by
        have h2 : (2 : ℝ) < Real.log (Real.log (Fintype.card G : ℝ)) := by
          linarith only [hlogG_big, hC₀]
        have h3 := Real.exp_lt_exp.mpr h2
        rw [Real.exp_log (by linarith only [hlogG_ge])] at h3
        exact hexp2.trans h3
      have h4 := Real.exp_lt_exp.mpr hlogG_gt6
      rw [Real.exp_log (by positivity)] at h4
      exact (hexp6.trans h4).le
    have hlog_lb :
        (1 / 2) * Real.log (Fintype.card G : ℝ) ≤ Real.log (α * (Fintype.card G : ℝ)) := by
      have hsqrt_le : (Fintype.card G : ℝ) ^ (1 / 2 : ℝ) ≤ α * (Fintype.card G : ℝ) := by
        have hlog8 : 1 ≤ (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 :=
          one_le_pow₀ hloglog_gt1.le
        have hinv_le : (Real.log (Fintype.card G : ℝ))⁻¹ ≤ α := by
          rw [inv_eq_one_div]; exact (div_le_div_of_nonneg_right hlog8 (by positivity)).trans hα_low
        have hlog_le_sqrt :
            Real.log (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos
            (show 0 < (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) by positivity)
          rw [Real.log_rpow (by positivity)] at h1
          have h4_le : (4 : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) := by
            have hpow : (4 : ℝ) ^ (4 : ℕ) ≤ (Fintype.card G : ℝ) :=
              (by norm_num : (4 : ℝ) ^ (4 : ℕ) = 256).trans_le hG_ge_256
            have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr
            norm_num at hr
            exact hr
          have hq_nn : 0 ≤ (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) := by positivity
          calc Real.log (Fintype.card G : ℝ) ≤ 4 * (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) := by
                linarith only [h1]
            _ ≤ (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) * (Fintype.card G : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right h4_le hq_nn
            _ = (Fintype.card G : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add (by positivity)]
                congr 1; norm_num
        calc (Fintype.card G : ℝ) ^ (1 / 2 : ℝ)
            = ((Fintype.card G : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (Fintype.card G : ℝ) := by
              rw [← Real.rpow_neg (by positivity), ← Real.rpow_add_one (by positivity)]
              congr 1; norm_num
          _ ≤ (Real.log (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ) := by gcongr
          _ ≤ α * (Fintype.card G : ℝ) := by gcongr
      calc (1 / 2) * Real.log (Fintype.card G : ℝ)
          = Real.log ((Fintype.card G : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow (by positivity)]
        _ ≤ Real.log (α * (Fintype.card G : ℝ)) := Real.log_le_log (by positivity) hsqrt_le
    have hlog_2α : Real.log (2 / α) ≤ 2 * Real.log (Real.log (Fintype.card G : ℝ)) := by
      have h2α : 2 / α ≤ 2 * Real.log (Fintype.card G : ℝ) := by
        have h1 : 1 ≤ (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 :=
          one_le_pow₀ hloglog_gt1.le
        have hinv : (Real.log (Fintype.card G : ℝ))⁻¹ ≤ α := by
          rw [inv_eq_one_div]; exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hα_low
        rw [div_le_iff₀ hα_pos]
        calc (2 : ℝ) = 2 * ((Real.log (Fintype.card G : ℝ))⁻¹ * Real.log (Fintype.card G : ℝ)) := by
              rw [inv_mul_cancel₀ (by positivity), mul_one]
          _ ≤ 2 * (α * Real.log (Fintype.card G : ℝ)) := by gcongr
          _ = 2 * Real.log (Fintype.card G : ℝ) * α := by ring
      calc Real.log (2 / α) ≤ Real.log (2 * Real.log (Fintype.card G : ℝ)) :=
            Real.log_le_log (by positivity) h2α
        _ = Real.log 2 + Real.log (Real.log (Fintype.card G : ℝ)) :=
            Real.log_mul two_ne_zero (by positivity)
        _ ≤ 2 * Real.log (Real.log (Fintype.card G : ℝ)) := by
            linarith only [Real.log_two_lt_d9, hloglog_gt1]
    have hub_small : C₀ * α⁻¹ * Real.log (2 / α) ^ 7 < (1 / 2) * Real.log (Fintype.card G : ℝ) := by
      have hα_inv : α⁻¹ ≤ Real.log (Fintype.card G : ℝ) /
          (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 := by
        calc α⁻¹ ≤ ((Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 /
              Real.log (Fintype.card G : ℝ))⁻¹ := inv_anti₀ (by positivity) hα_low
          _ = Real.log (Fintype.card G : ℝ) /
              (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8 := inv_div _ _
      have hlog2α_nn : 0 ≤ Real.log (2 / α) :=
        Real.log_nonneg ((one_le_div hα_pos).mpr (by linarith only [hα_le1]))
      calc C₀ * α⁻¹ * Real.log (2 / α) ^ 7
          ≤ C₀ * (Real.log (Fintype.card G : ℝ) / (Real.log (Real.log (Fintype.card G : ℝ))) ^ 8) *
              (2 * Real.log (Real.log (Fintype.card G : ℝ))) ^ 7 := by gcongr
        _ = (128 * C₀ / Real.log (Real.log (Fintype.card G : ℝ))) *
              Real.log (Fintype.card G : ℝ) := by
            field_simp; ring
        _ < (1 / 2) * Real.log (Fintype.card G : ℝ) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            rw [div_lt_iff₀ hloglog_pos]
            linarith only [hlogG_big]
    linarith only [hlog_lb, hlog_ub, hub_small]

end RothCounting

/-! ### Section 2: Roth's Theorem in `{1, ..., N}` (Theorem 1.1) -/

section RothNat

theorem addRothNumber_Icc_one (N : ℕ) :
    addRothNumber (Finset.Icc 1 N) = _root_.rothNumberNat N := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x; simp
  rw [hIcc, addRothNumber_Ico, Nat.add_sub_cancel]

private lemma natCast_zmod_injOn_Icc (N : ℕ) :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod (2 * N + 1))) (Finset.Icc 1 N : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  have h1 := ZMod.val_natCast_of_lt (by omega : x < 2 * N + 1)
  have h2 := ZMod.val_natCast_of_lt (by omega : y < 2 * N + 1)
  dsimp only at hxy
  rw [← h1, ← h2, hxy]

private lemma image_zmod_threeAPFree {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Finset.Icc 1 N)
    (hfree : ThreeAPFree (A : Set ℕ)) :
    let B : Finset (ZMod (2 * N + 1)) := A.image fun x : ℕ ↦ (x : ZMod (2 * N + 1))
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + z = (2 : ℕ) • y → x = y ∧ y = z := by
  intro B x hx y hy z hz heq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have haN := Finset.mem_Icc.mp (hAN ha)
  have hbN := Finset.mem_Icc.mp (hAN hb)
  have hcN := Finset.mem_Icc.mp (hAN hc)
  have hcast : (((a + c : ℕ) : ZMod (2 * N + 1))) = (((2 * b : ℕ) : ZMod (2 * N + 1))) := by
    push_cast; simpa [two_nsmul, two_mul] using heq
  have hval1 := ZMod.val_natCast_of_lt (by omega : a + c < 2 * N + 1)
  have hval2 := ZMod.val_natCast_of_lt (by omega : 2 * b < 2 * N + 1)
  have hnat : a + c = 2 * b := by rw [← hval1, ← hval2, hcast]
  have hab : a = b := hfree ha hb hc (by simpa [two_mul] using hnat)
  have hbc : b = c := hfree.eq_right ha hb hc (by simpa [two_mul] using hnat)
  exact ⟨congrArg Nat.cast hab, congrArg Nat.cast hbc⟩

/-- Quantitative logarithmic upper bound $r_3(N) \ll N (\log\log N)^C / \log N$ for all
$N \ge 3$, stated using Mathlib's `_root_.rothNumberNat`
(equal to `addRothNumber (Finset.Icc 1 N)`). -/
theorem rothNumberNat_bound :
    ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∀ N : ℕ, 3 ≤ N →
      (_root_.rothNumberNat N : ℝ) ≤
        K * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ C / Real.log (N : ℝ) := by
  obtain ⟨C, hC, hroth⟩ := roth_nonTrivial_threeAP_of_density_ge
  let K : ℝ := 3 * (2 : ℝ) ^ C * (12 : ℝ) ^ C + 1
  refine ⟨K, by positivity, C, hC, ?_⟩
  intro N hN3
  have hN_r : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
  have hlog3_gt : 12 / 11 < Real.log (3 : ℝ) := by
    have h1 : Real.exp 12 < (3 : ℝ) ^ (11 : ℕ) := by
      have hexp1 : Real.exp 1 < 27183 / 10000 := by linarith only [Real.exp_one_lt_d9]
      have hpow12 : Real.exp 12 = (Real.exp 1) ^ (12 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow12]
      have hlt12 : (Real.exp 1) ^ (12 : ℕ) < (27183 / 10000 : ℝ) ^ (12 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by norm_num)
      exact lt_trans hlt12 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 12) h1
    rw [Real.log_exp, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl]
  have hlogN_gt : 12 / 11 < Real.log (N : ℝ) :=
    hlog3_gt.trans_le (Real.log_le_log (by norm_num) hN_r)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlogN_gt]
  have hloglog_ge : 1 / 12 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (Real.log (N : ℝ))⁻¹ by positivity)
    rw [Real.log_inv] at h1
    have hinv : (Real.log (N : ℝ))⁻¹ ≤ 11 / 12 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hlogN_gt]
    linarith only [h1, hinv]
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith only [hloglog_ge]
  by_cases hN8 : N < 8
  · have hboundN : (_root_.rothNumberNat N : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast _root_.rothNumberNat_le N
    have hlogN_le3 : Real.log (N : ℝ) ≤ 3 := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_cast; omega
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith only [hl, Real.log_two_lt_d9]
    have hpow12 : (1 / 12 : ℝ) ^ C ≤ (Real.log (Real.log (N : ℝ))) ^ C :=
      Real.rpow_le_rpow (by norm_num) hloglog_ge hC.le
    have hprod_inv : (12 : ℝ) ^ C * (1 / 12 : ℝ) ^ C = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hK_ge : 3 * (12 : ℝ) ^ C ≤ K := by
      have h2C : (1 : ℝ) ≤ (2 : ℝ) ^ C := Real.one_le_rpow (by norm_num) hC.le
      have h12C_nn : 0 ≤ (12 : ℝ) ^ C := by positivity
      dsimp [K]
      nlinarith only [h2C, h12C_nn]
    have h1 : 3 ≤ K * (Real.log (Real.log (N : ℝ))) ^ C := by
      calc (3 : ℝ) = (3 * (12 : ℝ) ^ C) * (1 / 12 : ℝ) ^ C := by rw [mul_assoc, hprod_inv, mul_one]
        _ ≤ K * (Real.log (Real.log (N : ℝ))) ^ C :=
            mul_le_mul hK_ge hpow12 (by positivity) (by positivity)
    calc (_root_.rothNumberNat N : ℝ) ≤ (N : ℝ) := hboundN
      _ = (N : ℝ) * 3 / 3 := by ring
      _ ≤ (N : ℝ) * (K * (Real.log (Real.log (N : ℝ))) ^ C) / Real.log (N : ℝ) := by
          gcongr
      _ = K * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ C / Real.log (N : ℝ) := by ring
  · push Not at hN8
    have : NeZero (2 * N + 1) := ⟨by omega⟩
    have hodd : Odd (Fintype.card (ZMod (2 * N + 1))) := by
      rw [ZMod.card]; exact ⟨N, rfl⟩
    have hcard16 : 16 ≤ Fintype.card (ZMod (2 * N + 1)) := by
      rw [ZMod.card]; omega
    rw [← addRothNumber_Icc_one N]
    obtain ⟨A, hAN, hA_card, hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
    rw [← hA_card]
    let B : Finset (ZMod (2 * N + 1)) := A.image fun x : ℕ ↦ (x : ZMod (2 * N + 1))
    have hB_card : #B = #A :=
      Finset.card_image_of_injOn ((natCast_zmod_injOn_Icc N).mono (Finset.coe_subset.mpr hAN))
    by_contra! hgt
    have hdens_ge : (Real.log (Real.log (Fintype.card (ZMod (2 * N + 1)) : ℝ))) ^ C /
        Real.log (Fintype.card (ZMod (2 * N + 1)) : ℝ) ≤
        (#B : ℝ) / (Fintype.card (ZMod (2 * N + 1)) : ℝ) := by
      rw [hB_card, ZMod.card]
      have hcard_r : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith only [hN_r]
      have hlog_card_ge : Real.log (N : ℝ) ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith only [hN_r])
      have hlog_card_pos : 0 < Real.log ((2 * N + 1 : ℕ) : ℝ) :=
        by linarith only [hlogN_ge1, hlog_card_ge]
      have hlog_card_le : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        calc Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) :=
              Real.log_le_log (by positivity) (by push_cast; nlinarith only [hN_r])
          _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
      have hloglog_card_le :
          Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
        calc Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))
            ≤ Real.log (2 * Real.log (N : ℝ)) := Real.log_le_log hlog_card_pos hlog_card_le
          _ = Real.log 2 + Real.log (Real.log (N : ℝ)) := Real.log_mul two_ne_zero (by positivity)
          _ ≤ 2 * Real.log (Real.log (N : ℝ)) := by
              have h8 : (8 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN8
              have hlogN_8 : (2 : ℝ) < Real.log (N : ℝ) := by
                have h23 : (2 : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) :=
                  (by norm_num : (2 : ℝ) ^ (3 : ℕ) = 8).trans_le h8
                have hl := Real.log_le_log (by norm_num) h23
                rw [Real.log_pow] at hl
                norm_num at hl
                linarith only [hl, Real.log_two_gt_d9]
              have hlog2_lt : Real.log 2 < Real.log (Real.log (N : ℝ)) :=
                Real.log_lt_log zero_lt_two hlogN_8
              linarith only [hlog2_lt]
      have hpow_le : (Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) ^ C ≤
          (2 : ℝ) ^ C * (Real.log (Real.log (N : ℝ))) ^ C := by
        calc (Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) ^ C
            ≤ (2 * Real.log (Real.log (N : ℝ))) ^ C :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hlogN_ge1, hlog_card_ge]))
                hloglog_card_le hC.le
          _ = (2 : ℝ) ^ C * (Real.log (Real.log (N : ℝ))) ^ C :=
              Real.mul_rpow zero_le_two hloglog_pos.le
      have h3_2C : 3 * (2 : ℝ) ^ C ≤ K := by
        have h12C : (1 : ℝ) ≤ (12 : ℝ) ^ C := Real.one_le_rpow (by norm_num) hC.le
        have h2C_nn : 0 ≤ (2 : ℝ) ^ C := by positivity
        dsimp [K]
        nlinarith only [h12C, h2C_nn]
      calc (Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ))) ^ C / Real.log ((2 * N + 1 : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ C * (Real.log (Real.log (N : ℝ))) ^ C) / Real.log (N : ℝ) := by
            gcongr
        _ = (3 * (2 : ℝ) ^ C * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ C / Real.log (N : ℝ)) /
              (3 * (N : ℝ)) := by field_simp
        _ ≤ (K * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ C / Real.log (N : ℝ)) /
              (3 * (N : ℝ)) := by gcongr
        _ ≤ (#A : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by gcongr
    obtain ⟨x, hx, y, hy, z, hz, heq, hne⟩ := hroth hodd hcard16 hdens_ge
    exact hne (image_zmod_threeAPFree hAN hfree x hx y hy z hz heq)

/-- **Theorem 1.1 (`\label{thm:roth}`, Roth's theorem with logarithmic savings)**: for every
$\varepsilon > 0$, $r_3(N) \le N / (\log N)^{1 - \varepsilon}$ for all sufficiently large $N$. -/
theorem roth_o_one :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (_root_.rothNumberNat N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by
  obtain ⟨K, hK, C, hC, hbound⟩ := rothNumberNat_bound
  intro ε hε
  let nC : ℕ := max 1 ⌈C⌉₊
  have hnC_pos : 0 < nC := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hC_le_nC : C ≤ (nC : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let M : ℝ := max (2 * (nC : ℝ) * (K + 1) / ε) (16 * (nC : ℝ) ^ 2 / ε ^ 2)
  let N_thresh : ℕ := max 16 ⌈Real.exp (Real.exp M)⌉₊ + 1
  refine Filter.eventually_atTop.mpr ⟨N_thresh, fun N hN ↦ ?_⟩
  have hN3 : 3 ≤ N := by omega
  have hN_r : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have h1 : 1 < Real.log (3 : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
    exact h1.le.trans (Real.log_le_log (by norm_num) hN_r)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge1]
  have hloglog_ge_M : M < Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp (Real.exp M) < (N : ℝ) := by
      have hceil : Real.exp (Real.exp M) ≤ (⌈Real.exp (Real.exp M)⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈Real.exp (Real.exp M)⌉₊ : ℝ) < (N : ℝ) := by
        exact_mod_cast (show ⌈Real.exp (Real.exp M)⌉₊ < N by omega)
      exact lt_of_le_of_lt hceil hle
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  set u : ℝ := Real.log (Real.log (N : ℝ))
  have hu_pos : 0 < u := lt_trans (by dsimp [M]; positivity) hloglog_ge_M
  have hu_ge1 : 1 ≤ u := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 16 ≤ N by omega)
    have h1 : (1 : ℝ) < Real.log (Real.log 16) := one_lt_log_log_sixteen
    have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
    exact h1.le.trans (Real.log_le_log hlog16_pos (Real.log_le_log (by norm_num) h16))
  have hpoly_le : K * u ^ C ≤ (Real.log (N : ℝ)) ^ ε := by
    have hexp_u : Real.log (N : ℝ) = Real.exp u := (Real.exp_log hlogN_pos).symm
    set y : ℝ := ε * u / (2 * (nC : ℝ))
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hbase1 : K + 1 ≤ Real.exp y := by
      have hM1 : 2 * (nC : ℝ) * (K + 1) / ε < u := (le_max_left _ _).trans_lt hloglog_ge_M
      have h1 : 2 * (nC : ℝ) * (K + 1) < u * ε := (div_lt_iff₀ hε).mp hM1
      have hlin : K + 1 ≤ y := by
        dsimp [y]
        rw [le_div_iff₀ (by positivity)]
        linarith only [h1]
      exact hlin.trans ((by linarith only [hy0] : y ≤ y + 1).trans (Real.add_one_le_exp y))
    have hbase2 : u ≤ Real.exp y := by
      have hM2 : 16 * (nC : ℝ) ^ 2 / ε ^ 2 < u := (le_max_right _ _).trans_lt hloglog_ge_M
      have h16 : 16 * (nC : ℝ) ^ 2 < u * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hM2
      have hmul : u * (16 * (nC : ℝ) ^ 2) ≤ (ε * u) ^ 2 := by
        calc u * (16 * (nC : ℝ) ^ 2) ≤ u * (u * ε ^ 2) :=
              mul_le_mul_of_nonneg_left h16.le hu_pos.le
          _ = (ε * u) ^ 2 := by ring
      have hu_quad : u ≤ y ^ 2 / 4 := by
        calc u = u * (16 * (nC : ℝ) ^ 2) / (16 * (nC : ℝ) ^ 2) := by field_simp
          _ ≤ (ε * u) ^ 2 / (16 * (nC : ℝ) ^ 2) := div_le_div_of_nonneg_right hmul (by positivity)
          _ = y ^ 2 / 4 := by dsimp [y]; ring
      have hquad_exp : y ^ 2 / 4 ≤ Real.exp y := by
        have h1 : y / 2 ≤ Real.exp (y / 2) :=
          (by linarith only [hy0] : y / 2 ≤ y / 2 + 1).trans (Real.add_one_le_exp (y / 2))
        have h2 : (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hy0]) h1 2
        rw [← Real.exp_nat_mul] at h2
        have h2y : ((2 : ℕ) : ℝ) * (y / 2) = y := by norm_num; ring
        rw [h2y] at h2
        calc y ^ 2 / 4 = (y / 2) ^ 2 := by ring
          _ ≤ Real.exp y := h2
      exact hu_quad.trans hquad_exp
    have hprod_exp : (K + 1) * u ≤ Real.exp (ε * u / (nC : ℝ)) := by
      have h2y : y + y = ε * u / (nC : ℝ) := by dsimp [y]; ring
      calc (K + 1) * u ≤ Real.exp y * Real.exp y :=
            mul_le_mul hbase1 hbase2 hu_pos.le (Real.exp_pos y).le
        _ = Real.exp (y + y) := (Real.exp_add y y).symm
        _ = Real.exp (ε * u / (nC : ℝ)) := by rw [h2y]
    have huC_le : u ^ C ≤ u ^ nC := by
      rw [← Real.rpow_natCast u nC]
      exact Real.rpow_le_rpow_of_exponent_le hu_ge1 hC_le_nC
    calc K * u ^ C ≤ K * u ^ nC := mul_le_mul_of_nonneg_left huC_le hK.le
      _ ≤ (K + 1) ^ nC * u ^ nC := by
          have : K ≤ (K + 1) ^ nC :=
            (by linarith only [hK] : K ≤ K + 1).trans
              (le_self_pow₀ (by linarith only [hK]) hnC_pos.ne')
          gcongr
      _ = ((K + 1) * u) ^ nC := (mul_pow (K + 1) u nC).symm
      _ ≤ (Real.exp (ε * u / (nC : ℝ))) ^ nC := pow_le_pow_left₀ (by positivity) hprod_exp nC
      _ = Real.exp (ε * u) := by
          rw [← Real.exp_nat_mul]
          congr 1; field_simp
      _ = (Real.log (N : ℝ)) ^ ε := by
          rw [hexp_u, ← Real.exp_mul, mul_comm u ε]
  have hrpow_id : (Real.log (N : ℝ)) ^ ε / Real.log (N : ℝ) =
      1 / (Real.log (N : ℝ)) ^ (1 - ε) := by
    rw [div_eq_div_iff hlogN_pos.ne' (Real.rpow_pos_of_pos hlogN_pos _).ne', one_mul,
      ← Real.rpow_add hlogN_pos, add_sub_cancel, Real.rpow_one]
  calc (_root_.rothNumberNat N : ℝ)
      ≤ K * (N : ℝ) * u ^ C / Real.log (N : ℝ) := hbound N hN3
    _ = (N : ℝ) * ((K * u ^ C) / Real.log (N : ℝ)) := by ring
    _ ≤ (N : ℝ) * ((Real.log (N : ℝ)) ^ ε / Real.log (N : ℝ)) := by gcongr
    _ = (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ (1 - ε)) := by rw [hrpow_id]
    _ = (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by ring

end RothNat

end Papers.arxiv_1810_12791
