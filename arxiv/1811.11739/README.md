# Formalization of *Insertions Yielding Equivalent Double Occurrence Words* (`arXiv:1811.11739`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Daniel A. Cruz, Margherita Maria Ferrari, Nataša Jonoska,
Lukas Nabergall, and Masahico Saito, *Insertions Yielding Equivalent Double Occurrence Words*
(`arXiv:1811.11739`).

Every definition, lemma, proposition, theorem, corollary, remark, and worked example in the
compiled source (`Submission.tex`) is formalized and proved with zero
`sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three
minor local discrepancies identified in the source text (the $z = \epsilon$ boundary of Lemma
`lem_L-S`, interior factor removal in the first sentence of Lemma `lem_comp`, and the list of
maximal repeat words of $T_\rho(2, 3, 2)$ in the Section 3.2 example) are documented with formal
counterexamples and sharp repairs in [Formalization Notes](#formalization-notes); all downstream propositions,
corollaries, and main theorems hold as stated and are proved in full.

## Source & Attribution

- **Title**: *Insertions Yielding Equivalent Double Occurrence Words*
- **Author(s)**: Daniel A. Cruz, Margherita Maria Ferrari, Natasa Jonoska, Lukas Nabergall, Masahico Saito
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1811.11739 (`arXiv:1811.11739v3`); arXiv math.CO
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conventions

- General word concepts (`IsDOW`, `IsSOW`, `WordEquiv`, `IsRepeatWordIn`, `IsReturnWordIn`,
  `IsMaximalRepeatIn`, `IsMaximalReturnIn`, `IsPalindromeDOW`, `lem_L_S`, `lem_short`, and
  `lem_comp_*`) are polymorphic over an arbitrary alphabet `{α : Type*}` using `List α` and
  `Equiv.Perm α`.
- The ordered alphabet $\Sigma$ is represented by `ℕ` (0-based symbols `0, 1, 2, ...`, bounded
  below by `0`).
- Insertion indices $k, \ell$ are 1-based (`1 ≤ k ≤ ℓ ≤ w.length + 1`), matching the paper's index
  formulas verbatim (`k₁ = 1`, `|w| + 1`, `|w| - m + 1`, `m + 1`, `|w| - ℓ + 2`, `|w| - k + 2`).

## Module Map

All declarations live inside `namespace Papers.arxiv_1811_11739` and are re-exported by the
umbrella module `Papers/arxiv_1811_11739.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1811_11739/Defs.lean` | Core word predicates (`IsDOW`, `IsSOW`, `WordEquiv`, `IsAscendingOrder`, repeat/return/maximal/palindrome predicates), insertions (`Insertion`, `insertWord`, `EqualFor`, `Interleaving`, `Nested`, `Sequential`), canonical families (`repeatWordStd`, `returnWordStd`, `interleavingRetWord`, `nestedRepWord`, `tangledCord`), ascending-order uniqueness/existence, reversal equivariance, Remark `lem_equal-ins`, and Section 2 examples. |
| `Papers/arxiv_1811_11739/Background.lean` | Lemma `lem_L-S` (plus $z = \epsilon$ counterexample & boundary case), Lemma `lem_short`, Lemma `lem_comp` (counterexamples, sharp repairs, and unconditional repeat-vs-return part), and the five-way active-window reductions (`interleaving_five_split`, `nested_five_split`, `sequential_five_split`). |
| `Papers/arxiv_1811_11739/InterleavingNested.lean` | Section 3.1: lengths, DOW and palindrome properties of `repeatWordStd`, `returnWordStd`, `Int`, `Nes`; Proposition `prop_caseA`; Example `ex_a`; Proposition `prop_caseB`; Example `ex_b`; Proposition `prop_AB-conv`. |
| `Papers/arxiv_1811_11739/SequentialBase.lean` | Tangled-cord length, DOW, recursive step equivalence, `m = 0` characterization, `ν = 1` coincidence `T_ρ(1, m, j) = T_τ(1, m, j)`, Lemma `lem_z3`, and Lemma `lem_caseC1`. |
| `Papers/arxiv_1811_11739/Sequential.lean` | Section 3.2: sequential block structure, sequential same-kind theorem (`sequential_same_kind_of_nontrivial`), Proposition `prop_caseC2`, Example `ex_tc`, and Example `ex_c`. |
| `Papers/arxiv_1811_11739/TangledCords.lean` | Corollary `cor_C-conv`, Proposition `prop_palind`, non-tangled palindrome remark (`12324143`), maximal repeat/return example (`example_maximal_tangled`), maximal-ending theorems, and the tangled-cord parameter uniqueness proposition. |
| `Papers/arxiv_1811_11739/Converse.lean` | Section 4 converse Theorem `thm_conv` (all six clauses individually and bundled) and the closing remark (`Submission.tex:991–1001`). |
| `Papers/arxiv_1811_11739/MainResults.lean` | Section 3.3 Theorem `thm_repret`, Section 4 main classification Theorem `thm_main`, and Remark `rem_struc`. |

## Source-to-Lean Correspondence

| Paper Item (`Submission.tex`) | Lean Declaration (`Papers.arxiv_1811_11739.*`) |
| --- | --- |
| DOW, SOW, $\sim$, ascending order (`122–133`) | `IsDOW`, `IsSOW`, `WordEquiv`, `IsAscendingOrder`, `isAscendingOrder_unique`, `exists_isAscendingOrder_equiv` |
| Example (`135–137`) | `example_ascending_order` |
| Definition `j_insert` (`139–150`) | `Insertion`, `Insertion.rho`, `Insertion.tau`, `Insertion.ValidFor`, `insertWord`, `insertWord_isDOW` |
| Example `insert_ex` (`156–163`) | `example_insert_ex` |
| Reversal identity (`169`) | `insertWord_reverse_equiv` |
| Remark `lem_equal-ins` (`174–179`) | `eq_len_of_insertWord_equiv`, `insertWord_equiv_of_wordEquiv` |
| Definition `j_equal` (`183–186`) | `Insertion.EqualFor`, `eq_l_of_eq_k` |
| Lemma `lem_L-S` (`194–197`) | `lem_L_S`, `lem_L_S_nil`, `lem_L_S_nil_counterexample` (see [Formalization Notes](#formalization-notes)) |
| Lemma `lem_short` (`224–227`) | `lem_short` |
| Lemma `lem_comp` (`236–240`) | `lem_comp_repeat_return`, `lem_comp_repeat_repair`, `lem_comp_return_repair`, `lem_comp_repeat_counterexample`, `lem_comp_return_counterexample` (see [Formalization Notes](#formalization-notes)) |
| `Int(h, ν)` & `Nes(h, ν)` (`276–279, 333–335`) | `interleavingRetWord`, `nestedRepWord`, `interleavingRetWord_one_right`, `nestedRepWord_one_right` |
| Proposition `prop_caseA` (`285–293`) | `prop_caseA` |
| Example `ex_a` (`322–331`) | `example_ex_a` |
| Proposition `prop_caseB` (`337–345`) | `prop_caseB` |
| Example `ex_b` (`375–385`) | `example_ex_b` |
| Proposition `prop_AB-conv` (`387–415`) | `prop_AB_conv`, `prop_AB_conv_repeat`, `prop_AB_conv_interleaving`, `prop_AB_conv_nested`, `prop_AB_conv_return` |
| Lemma `lem_z3` (`440–442`) | `lem_z3` |
| Definition `tangled` (`471–479`) | `tangledCord`, `tangledCord_length`, `tangledCord_isDOW` |
| Example `ex_tc` (`484–498`) | `example_ex_tc` |
| Remarks on `T_σ(1, m, j)` & `T_σ(ν, 0, j)` (`500–509`) | `tangledCord_one_eq`, `tangledCord_zero_m_equiv` |
| Lemma `lem_caseC1` (`515–518`) | `lem_caseC1` |
| Proposition `prop_caseC2` (`545–548`) | `prop_caseC2` |
| Example `ex_c` (`723–734`) | `example_ex_c` |
| Corollary `cor_C-conv` (`736–738`) | `cor_C_conv` |
| Palindrome observations (`743–748`) | `IsPalindromeDOW`, `repeatWordStd_isPalindromeDOW`, `returnWordStd_isPalindromeDOW`, `interleavingRetWord_isPalindromeDOW`, `nestedRepWord_isPalindromeDOW` |
| Proposition `prop_palind` (`750–752`) | `prop_palind` |
| Non-tangled palindrome remark (`773–774`) | `remark_palindrome_non_tangled` |
| Definition of maximal repeat/return (`776–779`) | `IsMaximalRepeatIn`, `IsMaximalReturnIn` |
| Maximal repeat/return example (`781–795`) | `example_maximal_tangled` (see [Formalization Notes](#formalization-notes)) |
| Maximal ending remarks (`797–798`) | `tangledCord_rep_ends_maximal_repeat`, `tangledCord_ret_ends_maximal_return` |
| Uniqueness proposition (`800–807`) | `prop_tangledCord_unique_rep`, `prop_tangledCord_unique_ret` |
| Theorem `thm_repret` (`843–847`) | `thm_repret` |
| Theorem `thm_main` (`927–948`) | `thm_main` |
| Remark `rem_struc` (`950–967`) | `rem_struc` |
| Theorem `thm_conv` (`971–989`) | `thm_conv`, `thm_conv_1`–`thm_conv_6` |
| Closing remark (`991–1001`) | `remark_trivial_class_rep`, `remark_any_nonempty_dow`, `remark_adjacent_trivial` |

## Verification

Build and check all modules under Lean 4:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1811_11739'
lake exe axioms --module 'Papers.arxiv_1811_11739'
```

All declarations compile with zero `sorry`s and depend solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 5 (`Conclusion`) consists of prose remarks
and future-work discussion with no further formal claims.

## Formalization Notes

Source: Daniel A. Cruz, Margherita Maria Ferrari, Nataša Jonoska, Lukas Nabergall, and Masahico
Saito, *Insertions Yielding Equivalent Double Occurrence Words* (`arXiv:1811.11739`,
`Submission.tex`).

All three items below are minor local discrepancies. Each is formally accompanied by a
standard-Lean-axioms counterexample/disproof and its sharp repair; every downstream proposition,
lemma, corollary, and main theorem in the paper is unaffected and formally proved in full.

---

### 1. Boundary Case $z = \epsilon$ in Lemma `lem_L-S` (`Submission.tex:194–197, 213`)

**Compiled statement.** Lemma `lem_L-S` (`Submission.tex:194–197`) states that for $s \in \Sigma^+$,
$t, z \in \Sigma^*$, and an equivalence map $f$ with $f(sz) = zt$, there is a factorization
$s = s_1 s_2$ such that $z = f(s)\cdots f^{h-1}(s) f^h(s_1)$ and $t = f^h(s_2) f^{h+1}(s_1)$ for
$h = \lceil |z|/|s| \rceil$. Line 213 further remarks: "If $z = \epsilon$, then $f(t) = s$ and the
statement holds with $h = 0$ and $s = s_1$."

**Discrepancy.** When $z = \epsilon$, we have $h = 0$ and $f(s) = t$ (rather than $f(t) = s$).
Substituting $h = 0$ into the formula for $z$ gives $z = f^0(s_1) = s_1$, which forces
$s_1 = \epsilon$ and $s_2 = s$, whence $f^0(s_2) f^1(s_1) = s \neq f(s) = t$ whenever $f(s) \neq s$.
Conversely, setting $s_1 = s$ gives $z = f^0(s) = s \neq \epsilon$ since $s \in \Sigma^+$.

**Formalization.**
- Counterexample to the literal $h = 0$ formula:
  `Papers.arxiv_1811_11739.lem_L_S_nil_counterexample` (`Papers/arxiv_1811_11739/Background.lean`).
- Explicit $z = \epsilon$ boundary statement ($t = f(s)$):
  `Papers.arxiv_1811_11739.lem_L_S_nil`.
- General statement for all $z \neq \epsilon$ ($h = \lceil |z|/|s| \rceil \ge 1$):
  `Papers.arxiv_1811_11739.lem_L_S`.

---

### 2. Deletion of Interior Common Factors in Lemma `lem_comp` (`Submission.tex:236–238`)

**Compiled statement.** The first sentence of Lemma `lem_comp` (`Submission.tex:236–238`) states
that if $w \in \Sigma_{\mathrm{DOW}}$, $xx'$ and $yy'$ are two repeat (respectively return) words in
$w$, and $u \in x \cap y$, then $(x - u)(x' - u)$ (respectively $(x - u)(x' - u^R)$) and
$(y - u)(y' - u)$ (respectively $(y - u)(y' - u^R)$) are repeat (respectively return) words in $w$.

**Discrepancy.** Removing an interior factor $u$ from $x$ (or removing $u = x$, leaving the empty
word) need not preserve contiguity as a factor of $w$. For example:
- In the ascending DOW $w = 123123$, $x = 123$ and $y = 23$ form repeat words in $w$ with common
  factor $u = 2 \in x \cap y$, yet $x - u = 13$ is not a factor of $w$ and does not form a repeat
  word in $w$.
- In the ascending DOW $w = 123321$, $x = 123$ and $y = 23$ form return words in $w$ with common
  factor $u = 2 \in x \cap y$, yet $x - u = 13$ is not a factor of $w$ and does not form a return
  word in $w$.

The second sentence of Lemma `lem_comp` (`Submission.tex:239`, comparing a repeat word and a return
word in $w$) holds unconditionally as stated and is the only part of Lemma `lem_comp` invoked in
the rest of the paper (in Theorem `thm_repret`).

**Formalization.**
- Counterexamples to the literal first sentence:
  `Papers.arxiv_1811_11739.lem_comp_repeat_counterexample` and
  `Papers.arxiv_1811_11739.lem_comp_return_counterexample`
  (`Papers/arxiv_1811_11739/Background.lean`).
- Sharp repairs when $u$ is a proper prefix or proper suffix of $x$:
  `Papers.arxiv_1811_11739.lem_comp_repeat_repair` and
  `Papers.arxiv_1811_11739.lem_comp_return_repair`.
- Unconditional second sentence:
  `Papers.arxiv_1811_11739.lem_comp_repeat_return`.

---

### 3. Maximal Repeat Words of $T_\rho(2, 3, 2)$ in the Example at `Submission.tex:781–795`

**Compiled statement.** The example at `Submission.tex:781–795` computes
$T_\rho(2, 3, 2) = s_2 = 12345126734567$ and states (line 793) that "$T_\rho(2, 3, 2)$ contains four
maximal repeat words: $33$, $1212$, $4545$, and $6767$."

**Discrepancy.** In $s_2 = 12 \cdot (345) \cdot 1267 \cdot (345) \cdot 67$, the single occurrence
word $345$ occurs twice disjointly, so $345345$ is a repeat word in $s_2$. Both $33$ and $4545$
are proper factors of $345345$ and are therefore not maximal repeat words in $s_2$. The maximal
repeat words of $T_\rho(2, 3, 2)$ are $1212$, $345345$, and $6767$. (The second half of the example,
listing the maximal return words $1221$, $3443$, and $5665$ of $T_\tau(2, 4, 1)$, is completely
accurate.)

**Formalization.**
- `Papers.arxiv_1811_11739.example_maximal_tangled`
  (`Papers/arxiv_1811_11739/TangledCords.lean`) formally verifies the exact words $T_\rho(2, 3, 2)$
  and $T_\tau(2, 4, 1)$, proves `¬ IsMaximalRepeatIn [2]` and `¬ IsMaximalRepeatIn [3, 4]` for
  $T_\rho(2, 3, 2)$ (in 0-based notation), proves the maximal repeat words `[0, 1]`, `[2, 3, 4]`,
  and `[5, 6]` of $T_\rho(2, 3, 2)$, and proves the maximal return words `[0, 1]`, `[2, 3]`, and
  `[4, 5]` of $T_\tau(2, 4, 1)$.
