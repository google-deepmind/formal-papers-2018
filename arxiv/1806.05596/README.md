# A Static-Loop-Current Attack against the KLJN Secure Key Exchange System

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the paper *"A Static-Loop-Current Attack against the KLJN Secure Key Exchange System"* (`arXiv:1806.05596`).

## Source & Attribution

- **Title**: *A Static-Loop-Current Attack against the KLJN Secure Key Exchange System*
- **Author(s)**: Mutaz Y. Melhem, Laszlo B. Kish
- **Copyright**: Copyright © 2018 Mutaz Y. Melhem, Laszlo B. Kish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.05596 (`arXiv:1806.05596v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all analytical equations and security/attack theorems of `arXiv:1806.05596` (Sections 1.2, 2.1, 2.2, 3, and 4; Equations (1)–(18)) inside `namespace Papers.arxiv_1806_05596`, building directly on `Mathlib` Gaussian distributions and the strong law of large numbers, `TauCeti` error-function (`erf`) and Gaussian CDF characterizations, and `Cslib` / `CslibFrontier` discrete `PMF` metrics, biased `coin` products (`iid`), threshold Boolean functions (`strictMajority`), and binomial Hoeffding tail bounds.

The Monte Carlo simulations in Section 3 (testing $M = 700$ key bits at $N \in \{200, 500, 1000\}$ across $10^8 < T < 10^{18}\ \mathrm{K}$ with $R_L = 1\ \mathrm{k}\Omega$, $R_H = 10\ \mathrm{k}\Omega$, $\Delta f = 1\ \mathrm{MHz}$, and $U_{\mathrm{DC}} = 0.1\ \mathrm{V}$) are backed theoretically by the closed-form error-function tail law, strict majority dominance (`1/2 < p`), Hoeffding concentration (`p → 1` as `N → ∞`), asymptotic convergence `p → 1/2` as `T → ∞` or `Δf → ∞`, Equation (15)'s almost-sure convergence via the strong law of large numbers, and concrete non-degenerate probability-space realizations at Section 3's physical parameters.

## Module Structure

- `Papers/arxiv_1806_05596.lean` — Root module re-exporting all five submodules.
- `Papers/arxiv_1806_05596/Defs.lean` — Resistor configurations (`ResistorChoice`, `ExchangeBit`), physical parameter record (`KLJNParams`), Kirchhoff loop solution (`IsKirchhoffSolution`, `existsUnique_kirchhoffSolution`), and algebraic PSD, DC, AC, and threshold expressions (Equations (1)–(2), (4), (8)–(13)).
- `Papers/arxiv_1806_05596/IdealKLJN.lean` — Ideal KLJN analysis: Johnson–Nyquist PSDs, zero average power flow (Second Law of Thermodynamics), independence of wire voltage and loop current, joint Gaussian `LH`/`HL` indistinguishability, and same-resistor `LL`/`HH` distinguishability.
- `Papers/arxiv_1806_05596/LoopCurrentCircuit.lean` — Static-loop-current circuit equations (`wireCurrent`, `wireVoltage`), lossless-wire terminal invariance, loop-current distribution invariance between `LH` and `HL`, and asymmetric Gaussian wire-voltage laws (Equations (3)–(13)).
- `Papers/arxiv_1806_05596/ThresholdAttack.lean` — Error-function integral and exceedance probability (Equations (16)–(17)), continuous-to-discrete Gaussian-to-coin pushforward, threshold majority decision rules (Equation (14)), strict advantage `> 1 / 2`, Hoeffding amplification `→ 1`, and Equation (15) strong law of large numbers.
- `Papers/arxiv_1806_05596/AsymptoticsAndDefenses.lean` — Johnson-noise scaling (Equation (18)), `T → ∞` and `B_W → ∞` perfect-security limits, necessary-and-sufficient DC-cancellation defense, and concrete physical non-vacuity witnesses.

## Formalized Claims Correspondence

| Paper Locator | Content | Lean 4 Declaration(s) |
|---|---|---|
| §1.2, Eqs (1)–(2) | Wire voltage & loop current Johnson–Nyquist PSDs | `KLJNParams.voltagePSD`, `KLJNParams.currentPSD`, `variance_idealWireVoltage_div_bandwidth`, `variance_idealLoopCurrent_div_bandwidth` |
| §1.2 (ideal protocol) | Zero net power flow, `U ⟂ I`, `LH`/`HL` joint indistinguishability, `LL`/`HH` distinguishability | `expected_power_flow_eq_zero`, `indepFun_idealWireVoltage_idealLoopCurrent`, `idealJoint_LH_eq_HL`, `bob_resistor_unique_of_alice_and_voltagePSD`, `bob_resistor_unique_of_alice_and_currentPSD` |
| §2.1, Eqs (3)–(8) | Kirchhoff loop decomposition `I = I_DC + I_n`, `U = U_DCw + U_ACw`, wire terminal invariance, current `LH`/`HL` invariance | `existsUnique_kirchhoffSolution`, `wireCurrent`, `wireVoltage`, `wireVoltage_eq_wireCurrent_mul_add`, `isKirchhoffSolution_dc`, `hasLaw_wireCurrent`, `wireCurrent_LH_eq_HL_law`, `hasLaw_wireVoltage` |
| §2.1, Eqs (9)–(13) | Asymmetric wire DC means `U_HL < U_th < U_LH` (`U_DC > 0`), threshold `U_th = U_DC / 2`, common RMS noise `U_ACw` | `KLJNParams.uLH`, `KLJNParams.uHL`, `KLJNParams.uTh`, `KLJNParams.uTh_eq_midpoint`, `KLJNParams.uHL_lt_uLH`, `hasLaw_wireVoltage_exchangeBit`, `mean_wireVoltage_exchangeBit`, `variance_wireVoltage_exchangeBit` |
| §2.2(i)–(iii), Eq (14) | Empirical exceedance fraction `γ = N⁺ / N` and `LH`/`HL`/`undetermined` decision rule | `thresholdBits`, `aboveCount`, `aboveFraction`, `EveDecision`, `decisionOfBits`, `eveGuess`, `decisionOfBits_eq_guessLH_iff_half_lt_fraction`, `decisionOfBits_eq_guessHL_iff_fraction_lt_half`, `decisionOfBits_eq_undetermined_iff_fraction_eq_half` |
| §2.2–§3 (attack advantage & scaling in `N`) | Gaussian-to-coin pushforward, strict minority `<` strict majority, `p > 1/2` (odd `N` & fair tie-break), Hoeffding bound, `p → 1` as `N → ∞` | `map_thresholdBits_sampleMeasure`, `hasLaw_thresholdBits_of_iIndepFun`, `bitGuessWrongProbLH_lt_bitGuessSuccessProb`, `half_lt_bitGuessSuccessProb_odd`, `half_lt_bitGuessSuccessProbTieBreak`, `half_lt_bitGuessCorrectGivenDetermined`, `one_sub_exp_le_bitGuessSuccessProb`, `tendsto_bitGuessSuccessProb_atTop_one` |
| §2.2(iv), Eq (15) | Asymptotic guessing probability `lim n_cor / n_tot` over repeated exchanges | `bitExchangeRoundMeasure`, `isCorrectGuess`, `bitGuessSuccessProb_roundMeasure`, `strong_law_guessing_probability` |
| §3, Eqs (16)–(17) | Error-function integral & exceedance probability `p(U ≥ U_th)` | `erf_eq_one_div_sqrt_pi_integral`, `exceedanceProb`, `exceedanceProb_eq_erf`, `exceedanceProb_eq_effectiveNoise`, `exceedanceProb_eq_wireVoltage_prob`, `exceedanceProb_HL_eq_one_sub_LH` |
| §3 & §4(ii), Eq (18) | Johnson scaling `U_eff ∝ √(T Δf)` and perfect-security limit `p → 1/2` as `T → ∞` | `wireNoiseRMS_eq_const_mul_sqrt_temp_bandwidth`, `wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth`, `tendsto_exceedanceProb_temperature`, `tendsto_bitGuessSuccessProbTieBreak_temperature`, `tendsto_bitGuessSuccessProb_odd_temperature`, `bitGuessSuccessProbTieBreak_close_to_half_of_large_temperature` |
| §4(iii) | Bandwidth defense: `p → 1/2` as `B_W → ∞` | `tendsto_exceedanceProb_bandwidth`, `tendsto_bitGuessSuccessProbTieBreak_bandwidth`, `tendsto_bitGuessSuccessProb_odd_bandwidth`, `bitGuessSuccessProbTieBreak_close_to_half_of_large_bandwidth` |
| §4(i) | Compensating DC cancellation `uB_DC = uA_DC` iff `U_DCw(LH) = U_DCw(HL)`, zero statistical distance | `wireVoltageDC_LH_eq_HL_iff`, `loopCurrentDC_eq_zero_of_eq`, `wireVoltageDC_eq_of_eq`, `wireVoltage_LH_eq_HL_law_of_compensated`, `dist_iid_coin_zero_eq_zero`, `iid_coin_zero_eq_iid_uniform`, `bitGuessSuccessProbTieBreak_zero`, `bitGuessSuccessProb_zero_odd` |
| §3 (non-vacuity) | Joint realizations at `R_L = 1 kΩ`, `R_H = 10 kΩ`, `T = 10⁹ K`, `Δf = 1 MHz`, `U_DC = 0.1 V`, `N ∈ {200, 201}` | `section3Params`, `nonvacuity_circuit_realization`, `nonvacuity_infinite_round_attack` |

## Formalization Notes

- **Gaussian tail scale in Equation (16)** (`paper.md`, Section 3, line 196; `arXiv:1806.05596`): Equation (13) defines the RMS wire noise voltage $U_{\mathrm{ACw}} = \sqrt{4 k T B_W \frac{R_L R_H}{R_L + R_H}}$, so that $U(t) \sim \mathcal{N}(U_{\mathrm{DCw}}, U_{\mathrm{ACw}}^2)$. Equation (16) writes
  $$p\{U(t) \ge U_{\mathrm{th}}\} = 0.5\left[1 - \operatorname{erf}\left(\frac{U_{\mathrm{th}} - U_{\mathrm{DCw}}}{U_{\mathrm{eff}}}\right)\right]$$
  with $\operatorname{erf}(x) = \frac{1}{\sqrt{\pi}} \int_{-x}^x e^{-y^2}\,dy$ (Equation (17)), while Equation (18) specifies only the proportionality $U_{\mathrm{eff}} \propto \sqrt{T \Delta f}$. For a normal random variable with standard deviation $\sigma = U_{\mathrm{ACw}}$, the exact upper-tail formula carries $\sqrt{2}\,\sigma = \sqrt{2}\,U_{\mathrm{ACw}}$ in the denominator of $\operatorname{erf}$. Setting `KLJNParams.wireEffectiveNoise := √2 * p.wireNoiseRMS` reconciles Equation (16) (`Papers.arxiv_1806_05596.exceedanceProb_eq_effectiveNoise`) and Equation (18) (`Papers.arxiv_1806_05596.wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth`), whereas substituting the unscaled RMS $U_{\mathrm{ACw}}$ directly into Equation (16) strictly disagrees with $\mathbb{P}(U \ge U_{\mathrm{th}})$ whenever $U_{\mathrm{DC}} \neq 0$, as proved in `Papers.arxiv_1806_05596.exceedanceProb_unscaled_rms_ne`.
- **Editorial cross-reference note**: Section 4, item `(iii)` (`paper.md`, line 218) writes *"see Equations 18 and 20"*, although displayed equation numbering in `arXiv:1806.05596` concludes at Equation (18).
