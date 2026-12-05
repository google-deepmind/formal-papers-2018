# Trading T Gates for Dirty Qubits in State Preparation and Unitary Synthesis

Lean 4 (`v4.36.0`) formalization of Guang Hao Low, Vadym Kliuchnikov, and Luke Schaeffer,
*Trading T gates for dirty qubits in state preparation and unitary synthesis* (`arXiv:1812.00954v1`,
DOI `10.22331/q-2024-06-17-1375`).

All definitions and theorems live in `namespace Papers.arxiv_1812_00954` (re-exported by
[`Papers/arxiv_1812_00954.lean`](Papers/arxiv_1812_00954/)), built on canonical `Mathlib`,
`Cslib`, and `CslibFrontier` quantum carriers (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Circuit`,
`Cslib.Quantum.PlacedGate`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`,
`Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.traceDistance`) and proved unconditionally
under standard Lean axioms with zero `sorry`. Four minor discrepancies in literal statements of
the source paper are documented in [`## Formalization Notes`](#formalization-notes), each paired
with a public counterexample/disproof theorem under standard Lean axioms and a sharp repaired
formalization.

## Source & Attribution

- **Title**: *Trading T gates for dirty qubits in state preparation and unitary synthesis*
- **Author(s)**: Guang Hao Low, Vadym Kliuchnikov, Luke Schaeffer
- **Copyright**: Copyright © 2018 Guang Hao Low, Vadym Kliuchnikov, Luke Schaeffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.00954v1 (`arXiv:1812.00954v1`); DOI: https://doi.org/10.22331/q-2024-06-17-1375
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `CliffordT.lean` | Layered Clifford+T circuit model (`LayeredCircuit`), T-count, T-depth, Clifford depth, CNOT count, wire embeddings, parallel composition, adjoints |
| `Gadgets.lean` | `SWAP`, `CZ`, `G`/`G†`, controlled-`H`, Margolus 4-T Toffoli, 7-T exact Toffoli, Fredkin, and phase-incorrect Fredkin gadgets |
| `Fanout.lean` | Appendix B.1 linear (`CNOT_n`), ladder, and logarithmic-depth tree multi-target CNOT fanout (Table 3 rows 1–2) |
| `FanoutOpt.lean` | Appendix B.1 optimal depth-`⌈2 log₂((n+2)/2)⌉` multi-target CNOT fanout (`eq:CNOT_best_depth`, `eq:depth_cnot_n`, Table 3 row 3) |
| `SwapReg.lean` | Appendix B.2 self-inverse dirty-qubit toggling (`eq:multi-target-V`), linear-depth and logarithmic-depth `Swap_k` (Table 4 rows 1–2) |
| `SwapNetwork.lean` | Phase-incorrect 4k-T `Swap_k` (Table 4 row 3) and `N`-register `Swap` network (`main.tex:508-523`) |
| `Select.lean` | Unary-iteration `Select` (unitary and adaptive measurement-based) (`main.tex:250-255`, Table 2 row 1, Fig. 1a) |
| `SelectSwap.lean` | Clean and dirty-qubit `SelectSwap` data-lookup networks and optimal `λ = Θ(√(N/b))` T-count bound (Table 2 rows 3–4, Fig. 1c–d) |
| `GaussSynth.lean` | Exact `ℤ[1/√2, i]` dyadic unitary synthesis for single-qubit Clifford+T rotations |
| `SingleQubitSynth.lean` | `O(log(1/δ))`-T synthesis of phase states, `Z`-rotations, and Fourier catalyst `\|ℱ_b⟩` |
| `Indicator.lean` | Appendix C ancillary-free `O(N)`-T, `O(log² N)`-depth indicator circuit `U_n` (Theorem 1, `main.tex:600-620`) and blocked CNOT matrix layer |
| `LinearMap.lean` | `0`-T dirty-ancilla blocked parallel linear-map gadgets (`main.tex:639-641`) |
| `BooleanFunc.lean` | Appendix C Repaired Theorem 2 Parts 1 & 2 (`theorem2_part1`, `theorem2_part2`, `theorem2_part2_poly_b`) |
| `LightCone.lean` | Causal light-cone broadcast depth lower bound and disproof of literal Theorem 2 Part 2 |
| `PhaseGradient.lean` | Reversible ripple-carry modular adder `Add`, signed `Cadd_±` (`main.tex:726-740`), literal `main.tex:735` witness, and angle truncation |
| `PhaseMux.lean` | Dirty-qubit phase-gradient multiplexers (`main.tex:739-755`) and Grover–Rudolph prefix-probability tree |
| `StatePrepCatalyst.lean` | Pure state preparation given the phase-gradient catalyst `\|ℱ_b⟩` (Appendix D) |
| `StatePrep.lean` | Standalone fixed-`λ` pure state preparation (Table 1 rows 1–2) and level-adaptive `λ_w` `O(√(N log log N))` construction |
| `UnitarySynth.lean` | Householder reflections, Kliuchnikov's `K`-reflection decomposition, `isometrySynth`, and `unitarySynth` (Table 1 rows 3–4) |
| `AliasComparator.lean` | Exact diagonal trace distance, integer weight rounding, Walker's alias table, and `16(b + 2)`-T quantum comparator (`eq:comparator`) |
| `PurifiedStatePrep.lean` | Appendix A purified density-matrix state preparation with garbage (`purifiedStatePrep`, Table 1 rows 5–6) |
| `PauliAlgebra.lean` | Hermitian `q`-qubit Pauli algebra, Pauli basis expansion, Schur's lemma, Clifford group, `π/4`/`π/8` rotations, symplectic centralizers |
| `PauliCounting.lean` | Clifford cardinality, Gosset et al. canonical form (`eq:unique_circuits`), and BCHK2018 state counting (`main.tex:375-396`) |
| `LowerBounds.lean` | Haar-measure volume packing, `dataLookup_lower_bound`, `pureStatePrep_lower_bound`, `bchk2018_statePrep_lower_bound`, `isometrySynth_lower_bound` |
| `LowerBoundsRefutations.lean` | `purifiedStatePrep_lower_bound`, disproofs of literal Theorem 2 Part 1 and `main.tex:397`, and joint non-vacuity witnesses |

## Formalization Notes

1. **Theorem 2, Part 1 (`main.tex:630`, `arXiv:1812.00954v1`)**: The
   stated bound reads "`O(√N)` T gates using `O(bN)` dirty ancillary qubits" for an arbitrary
   function `f : {0, 1}^n → {0, 1}^b`, omitting the factor `√b` when `b` varies with `N = 2^n`
   (the proof at `main.tex:638-643` uses `O(√(bN))` T-gates for `b = O(N)` and `O(N)` T-gates
   when `b ≥ N`). In `Papers.arxiv_1812_00954.theorem2_part1_literal_disproof`, we prove under
   standard Lean axioms that for every constant `K : ℕ` there exist `n, b ≥ 1` (`b = 2^n`) and
   `f : (Fin n → Bool) → (Fin b → Bool)` such that every Clifford+T circuit implementing `f`
   with arbitrarily many clean or dirty ancillas satisfies `K * Nat.sqrt (2^n) < C.tCount`
   (in fact `2^n - n - 1 ≤ C.tCount`). The sharp repaired statement with `O(√(bN))` T-gates (and
   `≤ 56 N`), `O(bN)` dirty ancillas, and `O(log² N + log b)` depth is proved in
   `Papers.arxiv_1812_00954.theorem2_part1`.

2. **Theorem 2, Part 2 (`main.tex:630`, `arXiv:1812.00954v1`)**: The
   stated depth bound reads "`O(√(bN) / λ + log² N)`", omitting an additive `+ log b` term needed
   when `b` grows faster than `2^(log² N)`. By causal light-cone propagation in 2-qubit layered
   circuits (`Papers.arxiv_1812_00954.lightCone_broadcast_depth_lower_bound`), broadcasting a
   single input qubit to `b` output qubits requires depth `≥ log₂ b` regardless of ancilla count.
   `Papers.arxiv_1812_00954.theorem2_part2_literal_disproof` disproves the literal bound for
   every constant `K : ℕ` at `n = 1`, `b = 2^(2K + 1)`, `λ = Nat.sqrt (2b)`. The sharp repaired
   bound `O(√(bN) / λ + log² N + log b)` is proved in `Papers.arxiv_1812_00954.theorem2_part2`,
   and the specialization `Papers.arxiv_1812_00954.theorem2_part2_poly_b` recovers the exact
   `O(√(bN) / λ + log² N)` bound whenever `⌈log₂ b⌉ ≤ n²`.

3. **Lower-bound summary (`main.tex:397`, `arXiv:1812.00954v1`)**:
   Immediately after establishing the BCHK2018 counting inequality giving `Γ = Ω(√(N log(1/ε)))`
   (`main.tex:396`), line 397 writes `Ω(√(N log N log(1/ε)))`, which includes an extraneous
   `√(log N)` factor. In `Papers.arxiv_1812_00954.lower_bound_main397_literal_disproof`, we
   prove that for every constant `c > 0` there exists `n ≥ 2` such that every unit `n`-qubit
   state `ψ` can be prepared to error `1/4` (restoring all dirty qubits identically) using fewer
   than `c * √(2^n * n * log 4)` T-gates, via the level-adaptive `SelectSwap` construction
   `Papers.arxiv_1812_00954.pureStatePrep_adaptiveLam` (`O(√(N log log N))` T-gates at constant
   error). The faithful BCHK2018 lower bound `(1 / (8ε))^(2^n - 1) ≤ 4 * 4^(Γ(Γ + n))`
   (`Γ = Ω(√(N log(1/ε)))`) is proved in
   `Papers.arxiv_1812_00954.bchk2018_statePrep_lower_bound`.

4. **Controlled adder formula (`main.tex:735`, `arXiv:1812.00954v1`)**:
   The displayed definition writes `Cadd = Add ⊗ |0⟩⟨0| + Add ⊗ |1⟩⟨1|` with `Add` on both
   branches rather than `I ⊗ |0⟩⟨0| + Add ⊗ |1⟩⟨1|`, while the subsequent signed adder derivation
   (`main.tex:736-740`) uses the controlled gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Add` (conjugated by
   `X^{⊗ b}` on the `|1⟩` branch). `Papers.arxiv_1812_00954.cadd_literal_eq_tensor_id`
   witnesses that the literal RHS reduces to `Add ⊗ I`, and the intended signed controlled adder
   `Cadd_±` is formalized in `Papers.arxiv_1812_00954.caddSignedCircuit_eval_fourier` and
   `Papers.arxiv_1812_00954.caddSignedCircuit_tCount`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Table 2 row 1, Fig. 1a (`main.tex:235, 250-255`) | `selectUnitary_tCount_le`, `selectUnitary_tDepth_le`, `selectUnitary_eval_ket`, `selectAdaptive_tCount_le`, `selectAdaptive_evalBranch_ket` | `W : SelectWires m k b`, `1 ≤ N ≤ 2^k`, `data : ℕ → Fin b → Bool`; matches source index/ancilla/output layout | Exact `Select` action on computational basis with `O(N)` T-count (`≤ 8(N + k)` unitary, `≤ 4(N + k)` adaptive) | `LayeredCircuit`, `SelectWires`, `Cslib.Quantum.Qubits` | Exact wire disjointness, clean ancillas restored to `\|0⟩`, concrete non-degenerate wire witnesses | `FAITHFUL` |
| Table 2 rows 2–4, Fig. 1b–d (`main.tex:237-242, 256-290`) | `selectSwapClean_tCount_le`, `selectSwapDirty_tCount_le`, `selectSwapDirty_eval_ket`, `selectSwapDirty_eval_entangled_dirty`, `selectSwapDirty_optimal_bound` | `W : SelectSwapDirtyWires m k l b hl`, `1 ≤ N ≤ 2^k`, `data : ℕ → Fin b → Bool`; matches `λ = 2^l` clean/dirty bank layout | Exact data-lookup action restoring arbitrary (including entangled) dirty state `φ`, T-count `O(N/λ + bλ)` minimized at `O(√(bN))` | `SelectSwapDirtyWires`, `LayeredCircuit`, `Cslib.Quantum.Qubits` | Entangled dirty-state invariance proved by linearity; non-vacuity in `witness_selectSwap_phaseMux_add_nonempty` | `FAITHFUL` |
| Table 1 rows 1–2, Eq. (`eq:state_prep`), App. D (`main.tex:182-183, 295-330, 722-755`) | `pureStatePrep_fixedLam`, `pureStatePrep_adaptiveLam`, `statePrepCatalyst_error_le`, `statePrepCatalyst_tCount_le` | `l ≤ n`, unit `ψ : Qubits n` (`‖ψ‖ = 1`), `0 < δ`; matches arbitrary `2^n`-dim pure state and error `δ` | Standalone Clifford+T circuit restoring arbitrary dirty state `φ`, error `≤ δ ‖φ‖`, T-count `O(N/λ + λ log²(N/δ))` (fixed `λ`) and `O(√(Nb) + ...)` (adaptive `λ_w`) | `spTotalQubits`, `spEmbedClean`, `LayeredCircuit`, `Cslib.Quantum.Qubits` | Exact catalyst synthesis (`fourierState_approx_synthesis`), zero unproved rotation oracles, Bell-state witness in `witness_headline_synthesis_nonvacuous` | `FAITHFUL` |
| Table 1 rows 3–4, Eq. (`eq:unitary_synthesis`) (`main.tex:188-189, 338-350`) | `kliuchnikov_reflection_product`, `isometrySynth`, `unitarySynth` | `l ≤ n`, `K ≤ 2^n`, orthonormal columns `u : Fin K → Qubits n` (or `U ∈ unitaryGroup`), `0 < δ` | Clifford+T circuit approximating all `K` columns on `\|1, j⟩ ↦ \|0, u_j⟩` to error `≤ δ ‖φ‖` while restoring dirty `φ`, T-count `O(K (N/λ + λ log²(KN/δ)))` | `householderReflect`, `ctrlEmbed`, `spEmbedClean`, `Matrix.unitaryGroup` | Exact Householder telescoping error bound, full unitary specialization, 2-column witness in `witness_headline_synthesis_nonvacuous` | `FAITHFUL` |
| Table 1 rows 5–6, App. A (`main.tex:194, 409-439`, `eq:comparator`) | `exists_alias_table`, `comparatorCircuit_tCount_le`, `comparatorCircuit_eval_ket`, `purifiedStatePrep` | `l ≤ n`, nonnegative `a : Fin (2^n) → ℝ` with `0 < ∑ a`, `0 < ε` | Clifford+T circuit restoring dirty `φ` with reduced density matrix within trace distance `≤ ε` of `diag(a / ∑ a)` and T-count `O(N/λ + λ log(N/ε))` | `Cslib.Quantum.traceDistance`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.pureState`, `CompWires` | Exact `L¹` diagonal trace distance (`traceDistance_diagonal`), Walker alias table proved constructively, witness in `witness_headline_synthesis_nonvacuous` | `FAITHFUL` |
| Eq. (`eq:unique_circuits`), Data-lookup / state / isometry / purified lower bounds (`main.tex:352-374`) | `clifford_card_le`, `cliffordT_canonical_form`, `unique_cliffordT_circuits_card_le`, `dataLookup_lower_bound`, `pureStatePrep_lower_bound`, `isometrySynth_lower_bound`, `purifiedStatePrep_lower_bound` | `q`-qubit Clifford+T circuits of T-count `≤ Γ` approximating all functions / unit states / `K`-column isometries / distributions to error `ε > 0` | `≤ 4^(qΓ + 2q² + q)` distinct circuits up to global phase; matching Haar-measure packing bounds `qΓ = Ω(bN - q²)`, `Ω(N log(1/ε) - q²)`, `Ω(K(N-K) log(1/ε) - q²)` | `hermPauli`, `IsCliffordMatrix`, `LayeredCircuit`, `MeasureTheory.Measure.addHaar`, `Cslib.Quantum.traceDistance` | Global-phase invariance handled rigorously on all 4 lower bounds; Helstrom lower bound via Householder reflection; `ℓ¹` simplex sign-reflection bound | `FAITHFUL` |
| BCHK2018 measurement state-counting lower bound (`main.tex:375-396`) | `bchk2018_states_card_le`, `bchk2018_statePrep_lower_bound` | `n ≤ Γ`, `BCHKStateSpec Γ n hn` (post-selected commuting Pauli projections on `\|T⟩^{⊗ Γ}` + Clifford + partial trace), `0 < ε` | At most `4 · 4^(Γ(Γ + n))` distinct prepared states, yielding `(1 / (8ε))^(2^n - 1) ≤ 4 · 4^(Γ(Γ + n))` (`Γ = Ω(√(N log(1/ε)))`) | `BCHKStateSpec`, `bchkPrepState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.traceDistance` | Exact symplectic centralizer cardinality `4^Γ / 2`, Pauli basis expansion, Helstrom trace-distance packing | `FAITHFUL` |
| Lower-bound remark `Ω(√(N log N log(1/ε)))` (`main.tex:397`) | `lower_bound_main397_literal_disproof`, `bchk2018_statePrep_lower_bound` | Arbitrary constant `c > 0` at `ε = 1/4` | Literal `Ω(√(N log N log(1/ε)))` refuted via `pureStatePrep_adaptiveLam` (`O(√(N log log N))`); faithful `Ω(√(N log(1/ε)))` proved | `pureStatePrep_adaptiveLam`, `bchk2018_statePrep_lower_bound` | Standard Lean axioms only; universal over all unit `n`-qubit states and arbitrary dirty `φ` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| App. B.1, Table 3, Eqs. (`eq:CNOT_n`, `eq:CNOT_best_depth`, `eq:depth_cnot_n`) (`main.tex:445-504`) | `cnotFanoutLinear_*`, `cnotFanoutLadder_*`, `cnotFanoutTree_*`, `cnotMaxTargets_*`, `cnotOptDepth_le_ceil_log`, `cnotFanoutOpt_*` | Control `ctrl`, nodup target list `tgts` with `ctrl ∉ tgts` | Exact `CNOT_n` action with linear (`n`), tree (`2⌈log₂ n⌉ + 1`), and optimal (`≤ ⌈2 log₂((n+2)/2)⌉`) Clifford depth and `≤ 2n - 1` CNOTs, `0` T-gates | `LayeredCircuit`, `cnotMaxTargets`, `cnotOptDepth` | Exact wire-set containment and zero-ancilla verification | `FAITHFUL` |
| App. B.2, Table 4, Eqs. (`eq:swap_controlled`, `eq:multi-target-V`) (`main.tex:506-590`) | `selfInverseToggle_eval`, `swapRegLinear_*`, `swapRegLog_*`, `swapRegPhaseIncorrect_*`, `sum_swapStageCount`, `swapNetworkExact_*`, `swapNetworkPhaseIncorrect_*` | `W : SwapRegWires m k` / `W : SwapNetworkWires m k N b` (`1 ≤ N ≤ 2^k`) | Exact `Swap_k` in linear (`7k` T) and logarithmic (`14k` T, `O(log k)` depth) depth, phase-incorrect `4k`-T `Swap_k`, and `N`-register `Swap` network | `SwapRegWires`, `SwapNetworkWires`, `LayeredCircuit` | Zero ancillary qubits for `Swap_k`, exact stage pair sum `N - 1`, witness in `witness_comp_swapNetwork_linearMap_nonempty` | `FAITHFUL` |
| App. C Theorem 1 (`thm:indicator`, `main.tex:600-620`) | `indicatorCircuit_tCount_le`, `indicatorCircuit_depth_le`, `indicatorCircuit_eval_ket` | `n ≥ 1`, disjoint `n`-bit input and `2^n`-bit output wires (zero ancillas) | Exact `\|x⟩\|y⟩ ↦ \|x⟩\|e^(n)(x) ⊕ y⟩` in `O(2^n)` T-gates and `O(n²)` depth with zero ancillary qubits | `LayeredCircuit`, `indicatorVec` | Full recursion including `n = 1, 2` base cases and 2-layer dirty-half splitting | `FAITHFUL` |
| App. C Theorem 2 Part 1 (`main.tex:630, 634-644`) | `theorem2_part1_literal_disproof`, `theorem2_part1` | `1 ≤ n`, `1 ≤ b`, `f : (Fin n → Bool) → (Fin b → Bool)` | Literal `O(√N)` T-count refuted (`theorem2_part1_literal_disproof`); repaired `O(√(bN))` T-count (`≤ 56 N`), `O(bN)` dirty ancillas, `O(log² N + log b)` depth proved (`theorem2_part1`) | `LayeredCircuit`, `LinearMapWires`, `cliffordT_canonical_form` | Disproof holds for arbitrary `dAnc` under standard Lean axioms; repaired proof covers both `b ≤ N` and `b > N` regimes | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| App. C Theorem 2 Part 2 (`main.tex:630, 645-660`) | `theorem2_part2_literal_disproof`, `theorem2_part2`, `theorem2_part2_poly_b` | `1 ≤ n`, `1 ≤ b`, `1 ≤ λ ≤ √(bN)`, `f : (Fin n → Bool) → (Fin b → Bool)` | Literal `O(√(bN)/λ + log² N)` depth refuted (`theorem2_part2_literal_disproof`); repaired `O(√(bN)/λ + log² N + log b)` depth proved (`theorem2_part2`), specializing to `O(√(bN)/λ + log² N)` when `⌈log₂ b⌉ ≤ n²` (`theorem2_part2_poly_b`) | `LayeredCircuit`, `lightCone`, `LinearMapWires` | Disproof holds for arbitrary `dAnc` via `lightCone_broadcast_depth_lower_bound`; two-sided `p × q` blocking proved | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| App. D controlled adder (`main.tex:726-740`) | `addCircuit_fourier_eigenstate`, `cadd_literal_eq_tensor_id`, `caddSignedCircuit_tCount`, `caddSignedCircuit_eval_fourier` | `W : AddWires m b`, `ctrl` disjoint from `W`, `1 ≤ b` | Literal `Add ⊗ \|0⟩⟨0\| + Add ⊗ \|1⟩⟨1\| = Add ⊗ I` witnessed (`cadd_literal_eq_tensor_id`); intended signed `Cadd_±` applies `e^{±2πi x / 2^b}` on `\|ℱ_b⟩` with `8(b-1)` T-gates | `AddWires`, `fourierState`, `LayeredCircuit` | Clean carry ancillas restored to `\|0⟩`, witness in `witness_selectSwap_phaseMux_add_nonempty` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
