# Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks (`arXiv:1808.03881v1`)

Lean 4 formalization of the queueing stability region, online IID back-pressure policies, online
Markov-mobility policy, and OFDMA PRB scheduling algorithms from *Stability Analysis of
Device-to-Device Relay-Assisted Cellular Networks* (`arXiv:1808.03881v1`).

## Formalization Notes

The notes below record statement discrepancies and minor editorial typos observed while formalizing
the compiled LaTeX source `conference_041818.tex` (`arXiv:1808.03881v1`) of Soubhik Deb, Prasanna
Chaporkar, and Abhay Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular
Networks*. All disproofs below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using genuine `D2DNetwork` / `DiscreteD2DNetwork` / `Policy` /
Markov-kernel instances satisfying the paper's standing assumptions.

### 1. Equation (13) (line 225) omits direct cellular power `\ell_{i0k}`

- **Compiled source statement**: Equation (13) (`conference_041818.tex`, lines 224–226) states
  $$\sum_{s \in \mathcal{S}} \sum_{k=1}^M \pi_s w_{sk} \sum_{j \in [N],\, j \neq i} \ell_{ijk} \le \overline{P}_i,$$
  summing only over D2D links `j ∈ [N] \ {i}` and omitting the direct cellular link `j = 0`
  (`\ell_{i0k}`), whereas Eq. (1), Eq. (4), Eq. (5), and Eq. (14) sum over both cellular and D2D
  links (`j ∈ [N] ∪ {0} \ {i}`).
- **Mathematical consequence**: Without `\ell_{i0k}` in Eq. (13), a stationary randomized policy
  using a cellular schedule with `\ell_{i0k} > \overline{P}_i` and zero D2D power satisfies literal
  Eq. (13) at full duty cycle (`w_{sk} = 1`), whereas under the true average power constraint of
  Eq. (1) and Eq. (5) any feasible policy can only time-share that cellular schedule with the idle
  schedule up to duty cycle `\overline{P}_i / \ell_{i0k} < 1` (for example, achieving average
  cellular rate at most `1 / 2 < 1` on `ceEq13Net`, rather than `1`). Consequently, arrival rate
  `![1]` lies in literal Eq. (13) but outside the true stability region, violating the inclusion
  `\Lambda_{IID} \subseteq \overline{\mathcal{C}}_{IID}` of Theorem 1.
- **Counterexample & repaired formalization**:
  - `D2DNetwork.lambdaIIDLiteralPow` (`Counterexamples.lean`) encodes the literal D2D-only Eq. (13).
  - `ceEq13Net`, `ceEq13_mem_lambdaIIDLiteralPow`, and `ceEq13_notMem_systemStabilityRegionIID`
    (`Counterexamples.lean`) exhibit a 1-MS network with `\overline{P}_0 = 1`, cellular rate `1`
    at cellular power `2`, and zero D2D power, proving `![1] ∈ ceEq13Net.lambdaIIDLiteralPow _`
    while `![1] ∉ ceEq13Net.systemStabilityRegionIID _` (any feasible policy must time-share with
    the idle schedule and attains average cellular rate at most `1 / 2`).
  - The repaired region `D2DNetwork.lambdaIID` (`Basic.lean`) uses `D2DNetwork.stationaryPower`
    via `D2DNetwork.totalPower`, including both `powerBS` and `∑ j ≠ i, powerD2D`.

### 2. Definition 2(c) (line 180) uses `liminf` on incoming D2D relay rates

- **Compiled source statement**: Equation (6) (`conference_041818.tex`, lines 167–169) defines
  `\overline{\mu}_{ij}^\Delta = \liminf_{T\to\infty} \frac{1}{T}\sum_{n=1}^T \mu_{ij}^\Delta(n)`
  and Definition 2(c) (line 180) requires
  `\overline{\mu}_{iR}^\Delta \ge \sum_{j \in [N],\, j \neq i} \overline{\mu}_{ji}^\Delta` w.p. 1.
- **Mathematical consequence**: For non-stationary schedules whose empirical link averages oscillate,
  the `liminf` of incoming D2D transmissions can stay at or below the relay service rate
  `\overline{\mu}_{iR}^\Delta` while along geometric subsequences the empirical incoming D2D rate
  strictly exceeds the empirical relay service rate (so the `limsup` incoming rate exceeds
  `\overline{\mu}_{iR}^\Delta`). Under the literal `liminf` condition (`IsRateStableLiteral`), such
  a policy qualifies as rate stable even though the relay queue backlog grows linearly without
  bound. Moreover, the converse proof of Theorem 1 (`\overline{\mathcal{C}}_{IID} \subseteq
  \Lambda_{IID}`) extracts a convergent subsequence of empirical schedule frequencies along which
  incoming D2D traffic must be bounded above by relay service; using `limsup` on aggregate incoming
  relay arrivals (`IsRateStable`) ensures this subsequence inequality holds and rules out linear
  relay-queue growth.
- **Counterexample & repaired formalization**:
  - `D2DNetwork.IsRateStableLiteral` (`Defs.lean`) preserves the literal `liminf` condition.
  - `ceRelayNet`, `ceRelayPolicy`, `ceRelay_isRateStableLiteral`, `ceRelay_not_isRateStable`, and
    `ceRelay_relayQueue_unbounded` (`Counterexamples.lean`) construct a deterministic oscillating
    schedule on a 2-MS network at arrival rate `![1/3, 0]` (which itself lies in
    `ceRelayNet.lambdaIID`). For this schedule, the empirical incoming D2D rate to MS `1` converges
    to `1/3` along `T = 4^k` (giving `liminf = 1/3 ≤ 1/3 = avgRelayBSRate`) and to `2/3` along
    `T = 2 · 4^k` (giving `limsup = 2/3 > 1/3 = avgRelayBSRate`), demonstrating that `ceRelayPolicy`
    satisfies `IsRateStableLiteral` while failing `IsRateStable` and experiencing linear
    relay-queue growth `relayQ 1 ≥ (2 · 4^k + 4) / 3` along `T = 2 · 4^k`.
  - `D2DNetwork.IsRateStable` (`Defs.lean`) uses `limsup` in `D2DNetwork.avgRelayArrivalRate`,
    and `D2DNetwork.isRateStable_iff_isRateStableLiteral_of_tendsto` (`StabilityRegion.lean`) proves
    both coincide whenever empirical D2D link rates converge almost surely (in particular for
    stationary randomized policies).

### 3. Theorem 2 (line 320) writes `\Delta_{IID}^T` in place of `\Delta_{RW}^T`

- **Compiled source statement**: Theorem 2 (`conference_041818.tex`, lines 319–321 and proof lines
  345–346) states that `\Delta_{IID}^T` stabilizes the system under Markov mobility `s_{RW}(n)` for
  `\bm{\lambda} \in \Lambda_\epsilon` (Section IV Stage 3, lines 308–317, introduces `\Delta_{RW}^T`
  in Eq. (17) specifically for this purpose; line 359 similarly writes `\bl^{\Delta_{IID}^T}(n)`
  alongside `\bs_{RW}(n)`).
- **Mathematical consequence**: Executing decisions selected using an independent IID topology
  `s_{IID}(n)` rather than the actual current Markov topology `s_{RW}(n)` loses channel-state
  alignment and fails rate stability even strictly inside `\Lambda_\epsilon`.
- **Counterexample & repaired formalization**:
  - `ceRateSwitchNet`, `ceRateSwitch_mem_lambdaEpsInterior`, and
    `ceRateSwitch_not_isRateStable_iidDecision` (`RWCounterexamples.lean`) construct a 2-state
    channel-switching network with uniform `piUnif2` where `![5] ∈ lambdaEpsInterior _ (1 / 2)`
    yet any stationary decision rule driven by an independent `s_{IID}` achieves expected rate at
    most `4 < 5` almost surely.
  - Theorem 2 is formalized in `OnlineRandomWalk.lean` for `DiscreteD2DNetwork.onlineRWTStepKernel`
    (`\Delta_{RW}^T`).

### 4. Proof of Theorem 2 (lines 338–345) omits `1 / T` normalization in `\tau`

- **Compiled source statement**: Lines 339–345 of `conference_041818.tex` define the unnormalized
  count difference
  $$\tau = \lvert\text{number of states } s_1 \text{ in IID process} - \text{number of states } s_1 \text{ in Markov process}\rvert,$$
  state `\epsilon > \frac{1}{2}\max\{(N+1)\mu_{\max}\mathbb{E}[\tau],\, P_{\max}\mathbb{E}[\tau]\}`,
  and assert `\mathbb{E}[\tau] \to 0` as `T \to \infty`.
- **Mathematical consequence**: Over a block of length `T`, the unnormalized count difference does
  not vanish as `T \to \infty`; instead, after dividing by `T` (as in Cesàro total-variation
  distance `c(T)` or normalized empirical frequency discrepancy), the error vanishes as `T \to \infty`.
- **Counterexample & repaired formalization**:
  - `lazySymm2Kernel`, `isIrreducible_lazySymm2Kernel`, `isAperiodic_lazySymm2Kernel`,
    `invariant_lazySymm2Kernel`, `rwTwoStateExpectedTau`, `ceTau_ge_half`, and `ceTau_not_tendsto_zero`
    (`RWCounterexamples.lean`) prove that for a genuine irreducible aperiodic 2-state Markov chain
    and IID uniform comparison chain, `\mathbb{E}[\tau_T] ≥ 1 / 2` for every `T ≥ 1`.
  - `MixingError.lean` formalizes the normalized Cesàro total-variation mixing error
    `D2DNetwork.rwMixingError` with `D2DNetwork.tendsto_rwMixingError` (`c(T) → 0`), as well as
    `rwOccupancyError` and `tendsto_rwOccupancyError` (`\mathbb{E}[|N_T(s_0)/T - \pi(s_0)|] → 0`),
    which yield Theorem 2 in `OnlineRandomWalk.lean`.

### 5. Strict-interior requirements on `\Lambda_{IID}` (Lemmas 1–2) and `\Lambda_\epsilon` (Theorem 2)

- **Compiled source statement**: Lines 254, 258, 292, 297, and 320 of `conference_041818.tex` state
  Lemmas 1 and 2 for all arrival vectors in `\Lambda_{IID}` (writing `\mathcal{C}_{IID}^{\Delta_{IID}^o}
  = \overline{\mathcal{C}}_{IID} = \Lambda_{IID}`) and state Theorem 2 on
  `\Lambda_\epsilon := \{\bm{\lambda} \mid \bm{\lambda} + \epsilon J \in \Lambda_{IID}\}` without
  an explicit interior slack condition.
- **Mathematical consequence**:
  1. At a boundary rate `\lambda ∈ \Lambda_{IID} \setminus \Lambda_{IID}^\circ`, zero arrival
     slack leaves the queue chain null-recurrent rather than positive recurrent (`IsQueueChainStable`)
     under both `\Delta_{IID}^o` and `\Delta_{IID}^T`.
  2. Likewise, `\lambda ∈ \Lambda_\epsilon` (`\lambda + \epsilon J \in \Lambda_{IID}`) does not
     guarantee strict interior power or relay slack (`\lambda + \epsilon J \in \Lambda_{IID}^\circ`,
     defining `\Lambda_\epsilon^\circ := D2DNetwork.lambdaEpsInterior`). In particular, when
     `\overline{P}_i = 0`, a boundary rate `\lambda ∈ \Lambda_\epsilon \setminus \Lambda_\epsilon^\circ`
     can be supported by a zero-power schedule while `\Delta_{RW}^T` greedily activates a
     higher-rate positive-power schedule whenever `U_i < \max(X_i, Y_i)`, ratcheting the virtual
     power queue `U_i` upward without bound so no invariant probability distribution exists
     (`¬ IsQueueChainStable`).
- **Counterexamples & repaired formalization**:
  - `ceBoundaryDNet`, `ceBoundaryArr`, `ceBoundary_mem_lambdaIID`,
    `ceBoundary_not_isInteriorStabilizable`, `ceBoundary_not_isQueueChainStable_oneStep`, and
    `ceBoundary_not_isQueueChainStable_tStep` (`BoundaryCounterexamples.lean`) exhibit a single-MS
    network with symmetric `{0, 2}` arrivals of mean `λ = 1 ∈ \Lambda_{IID} \setminus \Lambda_{IID}^\circ`
    where neither `onlineIIDOneStepKernel` nor `onlineIIDTStepKernel` (for any `0 < T`) admits a
    finite-mean invariant probability measure (`¬ IsQueueChainStable`).
  - `cePowerRatchetNet`, `cePowerRatchetArr`, `cePowerRatchet_mem_lambdaEps_notMem_lambdaEpsInterior`,
    and `cePowerRatchet_not_isQueueChainStable_onlineRWTStep` (`Counterexamples.lean`) exhibit a
    single-MS network with `avgPowerLimit = ![0]`, mean arrival rate `![1] ∈ lambdaEps _ (1 / 2)`
    (via zero-power schedule `k = 1`, rate `2`), and positive-power schedule `k = 2` (power `1`,
    rate `3`), proving `![1] ∉ lambdaEpsInterior _ (1 / 2)` and
    `¬ IsQueueChainStable (cePowerRatchetNet.onlineRWTStepKernel Kernel.id T ...)` for every
    `0 < T`.
  - Lemmas 1–2 and Theorem 2 are proved cleanly on `D2DNetwork.IsInteriorStabilizable` and
    `D2DNetwork.lambdaEpsInterior` (`Basic.lean`, `OnlineIID.lean`, `OnlineRandomWalk.lean`).

### 6. Minor editorial cross-reference and notation typos (noted without counterexample)

- **Line 231 cross-reference**: Prose in Section III lists the three constraints as "(11), (11)
  and (13)", using a hardcoded "(11)" where Eq. (12) is intended between Eq. (11) and Eq. (13).
- **Line 137 index set**: `"For every i ∈ \mathbb{N}"` stands for `"For every i ∈ [N]"`, matching
  lines 130–152.
- **Equation (20) (lines 441–447)**: The no-relay cellular objective writes a residual inner sum
  `\sum_{j ∈ [N], j ≠ i} X_i(KT)\mu_{i0}(\bs_{RW}(n), \ell^{\Delta_{RW}^T}_{ij})` and mixes
  `U_i(n)` with `X_i(KT)`. `D2DNetwork.noRelayBackpressureWeight` (`Algorithms.lean`) formalizes
  the intended direct-to-BS no-relay specialization `∑ i, (x_i \mu_{i0}(s, k) - u_i \ell_{i0}(k))`
  and proves equality with `backpressureWeight` when D2D rates and powers vanish
  (`noRelayBackpressureWeight_eq_backpressureWeight`).

## Source & Attribution

- **Title**: *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
- **Author(s)**: Soubhik Deb, Prasanna Chaporkar, Abhay Karandikar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1808.03881 (`arXiv:1808.03881v1`); arXiv cs.NI (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `conference_041818.tex` (`arXiv:1808.03881v1`,
  lines 1–586 up to `\end{document}`, together with Figure 1 `Fig1.pdf`). Un-`\input`ed draft files
  in the source archive are not part of the compiled paper.
- **Axioms**: Every definition, theorem, lemma, and counterexample in `Papers/arxiv_1808_03881/`
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero custom axioms.
- **Mathematical vs. empirical boundary**: All compiled mathematical definitions, propositions,
  lemmas, theorems, and scheduling algorithms (Sections II–IV and Section V Algorithms 1–2 and
  Eq. (20)) are formalized. Section V numerical simulation plots (the ABG path-loss curves and
  50,000-slot Poisson arrival delay graphs in Figures 2a–2d) are empirical simulation results and
  are outside the formal proof scope.
- **Discrete network quantization & Markov-chain stability scope in Section IV**: Theorem 1
  (Section III) is proved for arbitrary real-valued networks (`D2DNetwork`) under pathwise rate
  stability (`D2DNetwork.IsRateStable`). In contrast, Lemmas 1–2 and Theorem 2 (Section IV) are
  proved for integer-quantized networks (`DiscreteD2DNetwork`, where link rates, transmit power
  tokens, and average power limits take values in `ℕ`, and exogenous arrivals are finitely bounded
  `PMF ℕ` distributions), matching the countable-state Markov-chain setting required by Foster's
  theorem in `[13, Theorem 2.2.3]` so bounded-backlog sublevel sets are finite. Accordingly,
  Lemmas 1–2 and Theorem 2 establish countable Markov-chain stability (`IsQueueChainStable`: finite
  mean return time to a finite nonempty set, existence of an invariant probability measure,
  positive recurrence on support, and finite stationary expected queue lengths) together with
  stationary invariant-measure expected transmit-power bounds
  (`DiscreteD2DNetwork.invariant_expected_totalPower_le`,
  `DiscreteD2DNetwork.invariant_expected_totalPower_le_onlineRWTStep`), rather than pathwise
  almost-sure `IsRateStable` or `\mathcal{C}_{IID}^{\Delta_{IID}^o}` region equality.
- **Statement clarifications and counterexamples**: Five compiled statement discrepancies (and three
  minor notation/cross-reference typos) in `arXiv:1808.03881v1` are documented with compiling
  counterexamples and sharp amended statements in `## Formalization Notes`. In particular:
  - Stationary power feasibility (`D2DNetwork.lambdaIID`) includes both D2D and direct cellular
    base-station power.
  - Relay-queue rate stability (`D2DNetwork.IsRateStable`) uses `limsup` for incoming D2D relay
    arrival rates.
  - Lemmas 1–2 and Theorem 2 are formulated on the strict interior regions
    `D2DNetwork.IsInteriorStabilizable` and `D2DNetwork.lambdaEpsInterior` (requiring
    `λ + ε J ∈ Λ_{IID}^\circ`), and Theorem 2 applies to the Markov-aware policy
    `onlineRWTStepKernel` (`\Delta_{RW}^T`) using the normalized Cesàro mixing deficit
    `rwMixingDeficit` (`η(T) → 0`, bounded via `rwMixingError` / `maxTvDist`).

## Module Map

All declarations live in `namespace Papers.arxiv_1808_03881`:

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1808_03881/Defs.lean) | Section II network, queue, policy, time-average, and rate-stability definitions |
| [`Basic.lean`](Papers/arxiv_1808_03881/Basic.lean) | Product mobility Markov chain, `\Lambda_{IID}`, `\Lambda_\epsilon`, discrete bridge, back-pressure `W` |
| [`Lyapunov.lean`](Papers/arxiv_1808_03881/Lyapunov.lean) | Quadratic Lyapunov drift, finite sublevels, irreducibility-free Foster–Lyapunov stability |
| [`StabilityRegion.lean`](Papers/arxiv_1808_03881/StabilityRegion.lean) | Section III Theorem 1 (`\overline{\mathcal{C}}_{IID} = \Lambda_{IID}`), randomized policy, `liminf`/`limsup` equivalence |
| [`OnlineIID.lean`](Papers/arxiv_1808_03881/OnlineIID.lean) | Section IV `\Delta_{IID}^o` (Eq. 14, Lemma 1), `M_2 / 2` stale perturbation, `\Delta_{IID}^T` (Eq. 16, Lemma 2) |
| [`Algorithms.lean`](Papers/arxiv_1808_03881/Algorithms.lean) | Section V Algorithms 1–2 (`OptPow`, bipartite matching), concrete `witnessPRBSys`, Eq. (20) baseline, `N = 2` grid witness |
| [`MixingError.lean`](Papers/arxiv_1808_03881/MixingError.lean) | Finite-horizon Markov block laws, matrix primitivity, mixing error `c(T) → 0`, mixing deficit `η(T) → 0`, occupancy discrepancy |
| [`OnlineRandomWalk.lean`](Papers/arxiv_1808_03881/OnlineRandomWalk.lean) | Section IV `\Delta_{RW}^T` (Eqs. 17–19), Theorem 2, invariant power feasibility, `N = 2` stability witness |
| [`Counterexamples.lean`](Papers/arxiv_1808_03881/Counterexamples.lean) | Counterexamples for Eq. (13) BS power, Def. 2 `liminf` relay rate, and `\Lambda_\epsilon` boundary ratchet at `\overline{P} = 0` |
| [`RWCounterexamples.lean`](Papers/arxiv_1808_03881/RWCounterexamples.lean) | Counterexamples for Theorem 2 `\Delta_{IID}^T` typo and unnormalized `\tau_T` discrepancy |
| [`BoundaryCounterexamples.lean`](Papers/arxiv_1808_03881/BoundaryCounterexamples.lean) | Sharpness counterexamples on `\Lambda_{IID} \setminus \Lambda_{IID}^\circ` for `\Delta_{IID}^o` and `\Delta_{IID}^T` |

## Source-to-Lean Correspondence

| Compiled Source Item | Lean 4 Declaration(s) |
|:--- |:--- |
| Section II grid & mobility model (lines 121–127, Fig. 1) | `GridPos`, `IsGridNeighbor`, `IsReflectedGridWalk`, `productTopologyKernel`, `existsUnique_stationary_productTopologyKernel` |
| Eq. (1) average power & virtual queue (lines 131–153) | `D2DNetwork.avgPower_le_of_virtualQueue_sublinear` |
| Eqs. (2)–(4) queue dynamics (lines 138–151) | `D2DNetwork.queueStep`, `D2DNetwork.queueStepSplit`, `DiscreteD2DNetwork.stepSplit` |
| Def. 1 scheduling policy & Eqs. (5)–(8) (lines 155–176) | `Policy`, `D2DNetwork.avgPower`, `D2DNetwork.avgLinkRate`, `D2DNetwork.avgOwnBSRate`, `D2DNetwork.avgRelayBSRate`, `D2DNetwork.avgRelayArrivalRate` |
| Defs. 2–4 rate stability, regions, optimality (lines 178–191) | `D2DNetwork.IsFeasible`, `D2DNetwork.IsRateStable`, `D2DNetwork.stabilityRegion`, `D2DNetwork.systemStabilityRegion`, `D2DNetwork.IsThroughputOptimal` |
| Eqs. (9)–(13) `\Lambda_{IID}` (lines 212–226) | `StationaryRandomizedPolicy`, `D2DNetwork.lambdaIID`, `D2DNetwork.IsInteriorStabilizable` |
| Theorem 1 (`\overline{\mathcal{C}}_{IID} = \Lambda_{IID}`, lines 228–232) | `D2DNetwork.systemStabilityRegion_subset_lambdaIID`, `D2DNetwork.exists_rateStable_stationaryRandomized`, `D2DNetwork.systemStabilityRegionIID_eq_lambdaIID` |
| Eq. (14) `\Delta_{IID}^o` & Eq. (15) Lyapunov (lines 247–265) | `D2DNetwork.backpressureWeight`, `D2DNetwork.optScheduleIdx`, `lyapunovSumSq`, `DiscreteD2DNetwork.onlineIIDOneStepKernel` |
| Lemma 1 (`\Delta_{IID}^o` stability, lines 256–280) | `DiscreteD2DNetwork.isQueueChainStable_onlineIIDOneStep`, `DiscreteD2DNetwork.invariant_expected_totalPower_le` |
| Eq. (16) `\Delta_{IID}^T`, `M_2 / 2` bound & Lemma 2 (lines 283–306) | `D2DNetwork.backpressureWeight_stale_sub_le`, `DiscreteD2DNetwork.lyapunovSumSq_staleBlockTrajectory_sub_le`, `DiscreteD2DNetwork.onlineIIDTStepKernel`, `DiscreteD2DNetwork.isQueueChainStable_onlineIIDTStep` |
| Eq. (17) `\Delta_{RW}^T` & Eqs. (18)–(19) (lines 309–337) | `DiscreteD2DNetwork.onlineRWTStepKernel`, `D2DNetwork.backpressureWeight_optScheduleIdx_eq_of_eq`, `D2DNetwork.backpressureWeight_optScheduleIdx_comp_le` |
| Theorem 2 (`\epsilon`-throughput optimality, lines 319–347) | `D2DNetwork.tendsto_rwMixingError`, `tendsto_rwMixingDeficit`, `tendsto_rwOccupancyError`, `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep`, `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep_eventually`, `DiscreteD2DNetwork.invariant_expected_totalPower_le_onlineRWTStep`, `exists_threshold_isQueueChainStable_witnessDNet` |
| Section V Algorithms 1–2 & Eq. (20) (lines 361–459) | `PRBSystem.optPow`, `PRBSystem.prbEdgeWeight`, `PRBSystem.exists_optimal_bipartiteMatching_backpressure`, `witnessPRBSys`, `exists_optimal_bipartiteMatching_backpressure_witnessPRBSys`, `D2DNetwork.noRelayBackpressureWeight_eq_backpressureWeight` |

## Build & Verification

```bash
lake build
```
