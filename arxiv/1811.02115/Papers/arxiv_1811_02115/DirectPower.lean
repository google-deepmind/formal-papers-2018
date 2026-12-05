module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoriia Korchemna, "Examples of defining
   groups by finite automata", arXiv:1811.02115v1, https://arxiv.org/abs/1811.02115v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1811_02115.Foundations
public import Papers.arxiv_1811_02115.GroupAB
public import Papers.arxiv_1811_02115.GroupABC

/-!
# Direct-Square and Direct-Power Automata over Unchanged Alphabets

This module formalizes the direct-product and direct-power automaton constructions of Victoriia
Korchemna, *Examples of defining groups by finite automata* (`arXiv:1811.02115v1`, Section 4 and
Remark 1), together with concrete specializations to `addingMachineAutomaton`, `automatonABC`, and
`automatonAB`, and counterexamples to the unedited transition formulas, in Lean with standard
axioms:

1. **Infinite-word interleaving (`interleaveInfWord`, `interleavePower`)**:
   Binary infinite-word mixing `a × b` on `ℕ → X` and general `L`-fold infinite-word mixing on
   `(Fin L → ℕ → X) → (ℕ → X)`, bundled bijections `interleaveInfWordEquiv` and
   `interleavePowerEquiv`, and compatibility at `L = 2`.
2. **General `L`-fold direct-power embeddings and automata (`embedDirectPower`,
   `directPowerAutomaton`, `directPowerAutomatonGroupIso`)**:
   Stride-`L` tree-automorphism embeddings `embedDirectPower L j : TreeAut X →* TreeAut X` acting
   on the `j`-th interleaved coordinate while fixing all positions `n % L ≠ j.1`, pairwise
   commutativity for distinct coordinates, the repaired `L`-fold direct-power Mealy automaton
   `directPowerAutomaton M L : TreeAut.MealyAutomaton (Q × Fin L) X` over the same alphabet `X`,
   and the unconditional group isomorphism
   `(directPowerAutomaton M L).automatonGroup ≃* (Fin L → M.automatonGroup)`.
3. **Explicit direct-square automaton and factor subgroups (`directSquareAutomaton`,
   `firstFactorSubgroup`, `secondFactorSubgroup`, `directSquareAutomatonGroupIso`)**:
   The `Q × Bool` direct-square Mealy automaton over `X`, interleaving action identities (1) and
   (2), parity-position invariance, cross-factor state commutativity, normality and factor
   isomorphisms `firstFactorSubgroup M ≃* M.automatonGroup` and
   `secondFactorSubgroup M ≃* M.automatonGroup`, internal direct-product decomposition
   `firstFactorSubgroup M ⊔ secondFactorSubgroup M = ⊤` and
   `firstFactorSubgroup M ⊓ secondFactorSubgroup M = ⊥`, the isomorphism
   `(directSquareAutomaton M).automatonGroup ≃* M.automatonGroup × M.automatonGroup`, and concrete
   instantiations on `addingMachineAutomaton`, `automatonABC` (`GroupABC`), and `automatonAB`
   (`GroupAB`).
4. **Counterexamples to unedited transition formulas (`rawPaperSquareAutomaton`,
   `rawPaperPowerAutomaton`)**:
   Literal encodings of the unedited formulas in Section 4 (line 287) and Remark 1 (lines
   298–300), proving on `addingMachineAutomaton` (2 states, 2-letter alphabet `Fin 2`) and
   `automatonABC` (4 states, 3-letter alphabet `Fin 3`) that the interleaving identities,
   position-modulo-`L` invariance, cross-state commutativity, and direct-power group isomorphisms
   all fail without the stationary wait transitions.

## Main declarations

- `Papers.arxiv_1811_02115.interleaveInfWord`,
  `Papers.arxiv_1811_02115.interleaveInfWordEquiv`,
  `Papers.arxiv_1811_02115.interleavePower`,
  `Papers.arxiv_1811_02115.interleavePowerEquiv`
- `Papers.arxiv_1811_02115.embedDirectPower`,
  `Papers.arxiv_1811_02115.commute_embedDirectPower`,
  `Papers.arxiv_1811_02115.embedDirectPower_smul_interleavePower`,
  `Papers.arxiv_1811_02115.embedDirectPower_smul_apply_of_mod_ne`,
  `Papers.arxiv_1811_02115.directPowerAutomaton`,
  `Papers.arxiv_1811_02115.toTreeAut_directPowerAutomaton`,
  `Papers.arxiv_1811_02115.directPowerAutomatonGroupIso`
- `Papers.arxiv_1811_02115.directSquareAutomaton`,
  `Papers.arxiv_1811_02115.toTreeAut_directSquareAutomaton_false_smul_interleaveInfWord`,
  `Papers.arxiv_1811_02115.toTreeAut_directSquareAutomaton_true_smul_interleaveInfWord`,
  `Papers.arxiv_1811_02115.commute_toTreeAut_directSquareAutomaton`,
  `Papers.arxiv_1811_02115.firstFactorSubgroup`,
  `Papers.arxiv_1811_02115.secondFactorSubgroup`,
  `Papers.arxiv_1811_02115.firstFactorSubgroupIso`,
  `Papers.arxiv_1811_02115.secondFactorSubgroupIso`,
  `Papers.arxiv_1811_02115.directSquareAutomatonGroupIso`,
  `Papers.arxiv_1811_02115.activeStateSet_automatonABC`,
  `Papers.arxiv_1811_02115.activeStateSet_automatonAB`,
  `Papers.arxiv_1811_02115.groupABCSquareIsoDirectSquareAutomatonGroup`,
  `Papers.arxiv_1811_02115.groupABCPowerIsoDirectPowerAutomatonGroup`,
  `Papers.arxiv_1811_02115.groupABSquareIsoDirectSquareAutomatonGroup`,
  `Papers.arxiv_1811_02115.groupABPowerIsoDirectPowerAutomatonGroup`
- `Papers.arxiv_1811_02115.rawPaperSquareAutomaton`,
  `Papers.arxiv_1811_02115.exists_rawPaperSquareAutomaton_addingMachine_true_smul_ne`,
  `Papers.arxiv_1811_02115.exists_rawPaperSquareAutomaton_addingMachine_false_smul_ne`,
  `Papers.arxiv_1811_02115.not_commute_rawPaperSquareAutomaton_addingMachine`,
  `Papers.arxiv_1811_02115.isEmpty_rawPaperSquareAutomaton_addingMachine_mulEquiv`,
  `Papers.arxiv_1811_02115.not_commute_rawPaperSquareAutomaton_automatonABC`,
  `Papers.arxiv_1811_02115.rawPaperPowerAutomaton`,
  `Papers.arxiv_1811_02115.exists_rawPaperPowerAutomaton_addingMachine_three_mod_ne`,
  `Papers.arxiv_1811_02115.isEmpty_rawPaperPowerAutomaton_addingMachine_three_mulEquiv`

## Source correspondence

- `DefGroupsByAutomata.tex` (`arXiv:1811.02115v1`):
  - Section 4 ("Automaton, defining a direct product $G \times G$", lines 273–295):
    - Infinite-word mixing $a \times b$ (line 275): `interleaveInfWord`, `interleaveInfWordEquiv`.
    - Repaired direct-square automaton $B$ (lines 284–288): `directSquareAutomaton`.
    - Identities (1) and (2) (lines 290–293):
      `toTreeAut_directSquareAutomaton_false_smul_interleaveInfWord`,
      `toTreeAut_directSquareAutomaton_true_smul_interleaveInfWord`.
    - Parity support, commutativity, normal subgroups $G_1, G_2 \le G_B$, factor isomorphisms
      $\phi, \psi$, and $G_B \simeq G \times G$ (lines 294–295):
      `toTreeAut_directSquareAutomaton_false_smul_two_mul_add_one`,
      `toTreeAut_directSquareAutomaton_true_smul_two_mul`,
      `commute_toTreeAut_directSquareAutomaton`, `firstFactorSubgroup`, `secondFactorSubgroup`,
      `normal_firstFactorSubgroup`, `normal_secondFactorSubgroup`, `firstFactorSubgroupIso`,
      `secondFactorSubgroupIso`, `firstFactorSubgroup_sup_secondFactorSubgroup`,
      `firstFactorSubgroup_inf_secondFactorSubgroup`, `directSquareAutomatonGroupIso`.
  - Remark 1 ($L$-fold direct powers $G^L$, lines 296–303):
    `interleavePower`, `interleavePowerEquiv`, `embedDirectPower`, `commute_embedDirectPower`,
    `embedDirectPower_smul_interleavePower`, `embedDirectPower_smul_apply_of_mod_ne`,
    `directPowerAutomaton`, `toTreeAut_directPowerAutomaton`,
    `toTreeAut_directPowerAutomaton_smul_apply_of_mod_ne`, `directPowerAutomatonGroupIso`.

## Formalization notes

- In `DefGroupsByAutomata.tex` (`arXiv:1811.02115v1`), Section 4,
  line 287 writes $q_i^2 = (q_{N(i,1)}^1, \dots, q_{N(i,d)}^1)$, advancing the state index along
  the transition function $N(i, x)$ during the inactive step on odd-positioned letters (1-based)
  instead of holding state $q_i$ unchanged via $q_i^2 = (q_i^1, \dots, q_i^1)$. On the 2-state
  binary adding machine (`addingMachineAutomaton`), the unedited formula (`rawPaperSquareAutomaton`)
  violates both (1) and (2), fails to make $q_i^1$ and $q_j^2$ commute, and generates a
  non-abelian group not isomorphic to $\mathbb{Z} \times \mathbb{Z}$
  (`isEmpty_rawPaperSquareAutomaton_addingMachine_mulEquiv`).
- Similarly, in Remark 1, lines 299–300 write
  $q_i^j = (q_{N(i,1)}^{j+1}, \dots, q_{N(i,d)}^{j+1})$ ($2 \le j \le L - 1$) and
  $q_i^L = (q_{N(i,1)}^1, \dots, q_{N(i,d)}^1)$, both advancing $N(i, x)$ on inactive steps and
  incrementing rather than decrementing the phase $j \pmod L$ (so $q_i^j$ reaches superscript $1$
  after $L + 1 - j$ steps instead of $j - 1$ steps). For $L = 3$ on `addingMachineAutomaton`,
  `rawPaperPowerAutomaton` violates the position-modulo-$L$ invariance claim on line 302 under
  both 0-based and 1-based indexing (`exists_rawPaperPowerAutomaton_addingMachine_three_mod_ne`)
  and generates a non-abelian group not isomorphic to $\mathbb{Z}^3$
  (`isEmpty_rawPaperPowerAutomaton_addingMachine_three_mulEquiv`). Replacing inactive transitions
  with $q_i^j = (q_i^{j-1}, \dots, q_i^{j-1})$ (`directPowerAutomaton`) repairs all claims.
-/

@[expose] public section

namespace Papers.arxiv_1811_02115

/-! ### 1. Binary and `L`-Fold Infinite-Word Interleaving -/

section Interleaving

variable {X : Type*}

/-- Binary infinite-word interleaving `a × b : ℕ → X` sending even positions `2 * k` to `a k`
and odd positions `2 * k + 1` to `b k` (matching 1-based $a_1 b_1 \dots a_n b_n \dots$). -/
def interleaveInfWord (a b : ℕ → X) : ℕ → X :=
  fun n ↦ if n % 2 = 0 then a (n / 2) else b (n / 2)

/-- Definitional unfolding of `interleaveInfWord a b`. -/
theorem interleaveInfWord_def (a b : ℕ → X) :
    interleaveInfWord a b = fun n ↦ if n % 2 = 0 then a (n / 2) else b (n / 2) := rfl

/-- Coordinatewise evaluation of `interleaveInfWord a b` at `n`. -/
theorem interleaveInfWord_apply (a b : ℕ → X) (n : ℕ) :
    interleaveInfWord a b n = if n % 2 = 0 then a (n / 2) else b (n / 2) := rfl

/-- At even indices `2 * k`, `interleaveInfWord a b` reads `a k`. -/
@[simp, grind =] theorem interleaveInfWord_two_mul (a b : ℕ → X) (k : ℕ) :
    interleaveInfWord a b (2 * k) = a k := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [interleaveInfWord, hmod, hdiv]

/-- At odd indices `2 * k + 1`, `interleaveInfWord a b` reads `b k`. -/
@[simp, grind =] theorem interleaveInfWord_two_mul_add_one (a b : ℕ → X) (k : ℕ) :
    interleaveInfWord a b (2 * k + 1) = b k := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [interleaveInfWord, hmod, hdiv]

/-- Canonical bijection `((ℕ → X) × (ℕ → X)) ≃ (ℕ → X)` given by binary infinite-word
interleaving. -/
def interleaveInfWordEquiv (X : Type*) : ((ℕ → X) × (ℕ → X)) ≃ (ℕ → X) where
  toFun p := interleaveInfWord p.1 p.2
  invFun w := (fun k ↦ w (2 * k), fun k ↦ w (2 * k + 1))
  left_inv p := by ext k <;> simp
  right_inv w := by
    funext n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simpa [interleaveInfWord, h0] using congrArg w (show 2 * (n / 2) = n by omega)
    · simpa [interleaveInfWord, h1] using congrArg w (show 2 * (n / 2) + 1 = n by omega)

/-- Forward evaluation of `interleaveInfWordEquiv X` at `(a, b)`. -/
@[simp, grind =] theorem interleaveInfWordEquiv_apply (a b : ℕ → X) :
    interleaveInfWordEquiv X (a, b) = interleaveInfWord a b := rfl

/-- First component of `(interleaveInfWordEquiv X).symm w` extracts even coordinates. -/
@[simp, grind =] theorem interleaveInfWordEquiv_symm_fst (w : ℕ → X) (k : ℕ) :
    ((interleaveInfWordEquiv X).symm w).1 k = w (2 * k) := rfl

/-- Second component of `(interleaveInfWordEquiv X).symm w` extracts odd coordinates. -/
@[simp, grind =] theorem interleaveInfWordEquiv_symm_snd (w : ℕ → X) (k : ℕ) :
    ((interleaveInfWordEquiv X).symm w).2 k = w (2 * k + 1) := rfl

/-- `L`-fold infinite-word interleaving sending index `n` to `f (n mod L) (n / L)`. -/
def interleavePower (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) : ℕ → X :=
  fun n ↦ f ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ (n / L)

/-- Definitional unfolding of `interleavePower L f`. -/
theorem interleavePower_def (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) :
    interleavePower L f = fun n ↦ f ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ (n / L) := rfl

/-- Coordinatewise evaluation of `interleavePower L f` at `n`. -/
theorem interleavePower_apply (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) (n : ℕ) :
    interleavePower L f n = f ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ (n / L) := rfl

/-- Evaluating `interleavePower L f` at `k * L + j.1` recovers `f j k`. -/
@[simp, grind =] theorem interleavePower_mul_add (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) (k : ℕ)
    (j : Fin L) : interleavePower L f (k * L + j.1) = f j k := by
  have hmod : (k * L + j.1) % L = j.1 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hdiv : (k * L + j.1) / L = k := by
    rw [Nat.mul_comm k L, Nat.mul_add_div (NeZero.pos L), Nat.div_eq_of_lt j.2, Nat.add_zero]
  rw [interleavePower_apply, (Fin.ext hmod : ⟨(k * L + j.1) % L, _⟩ = j), hdiv]

/-- Evaluating `interleavePower L f` at `L * k + j.1` recovers `f j k`. -/
@[simp, grind =] theorem interleavePower_mul_left_add (L : ℕ) [NeZero L] (f : Fin L → ℕ → X)
    (k : ℕ) (j : Fin L) : interleavePower L f (L * k + j.1) = f j k := by
  rw [Nat.mul_comm L k, interleavePower_mul_add]

/-- Evaluating `interleavePower L f` at `j.1` recovers `f j 0`. -/
@[simp, grind =] theorem interleavePower_coe_fin (L : ℕ) [NeZero L] (f : Fin L → ℕ → X)
    (j : Fin L) : interleavePower L f j.1 = f j 0 := by
  simpa using interleavePower_mul_add L f 0 j

/-- Canonical bijection `(Fin L → ℕ → X) ≃ (ℕ → X)` given by `L`-fold infinite-word
interleaving. -/
def interleavePowerEquiv (X : Type*) (L : ℕ) [NeZero L] : (Fin L → ℕ → X) ≃ (ℕ → X) where
  toFun := interleavePower L
  invFun w j k := w (k * L + j.1)
  left_inv f := funext fun j ↦ funext fun k ↦ interleavePower_mul_add L f k j
  right_inv w := funext fun n ↦ congrArg w (by rw [Nat.mul_comm, Nat.div_add_mod])

/-- Forward evaluation of `interleavePowerEquiv X L` at `f`. -/
@[simp, grind =] theorem interleavePowerEquiv_apply (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) :
    interleavePowerEquiv X L f = interleavePower L f := rfl

/-- Inverse evaluation of `interleavePowerEquiv X L` at `w`, `j`, and `k`. -/
@[simp, grind =] theorem interleavePowerEquiv_symm_apply (L : ℕ) [NeZero L] (w : ℕ → X)
    (j : Fin L) (k : ℕ) : (interleavePowerEquiv X L).symm w j k = w (k * L + j.1) := rfl

/-- Two-way specialization: `interleavePower 2 ![a, b]` agrees with `interleaveInfWord a b`. -/
theorem interleavePower_two_eq_interleaveInfWord (a b : ℕ → X) :
    interleavePower 2 ![a, b] = interleaveInfWord a b := by
  funext n
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [(by omega : n = 2 * (n / 2)), interleaveInfWord_two_mul]
    simpa using interleavePower_mul_left_add 2 ![a, b] (n / 2) 0
  · rw [(by omega : n = 2 * (n / 2) + 1), interleaveInfWord_two_mul_add_one]
    simpa using interleavePower_mul_left_add 2 ![a, b] (n / 2) 1

/-- One-block decomposition of `interleavePower L f` into its initial `L`-letter block followed by
`interleavePower L` of the shifted tails `TreeAut.wordDrop (f i) 1`. -/
theorem interleavePower_eq_prependWord (L : ℕ) [NeZero L] (f : Fin L → ℕ → X) :
    interleavePower L f =
      TreeAut.prependWord (List.ofFn fun i : Fin L ↦ f i 0)
        (interleavePower L fun i : Fin L ↦ TreeAut.wordDrop (f i) 1) := by
  funext n
  rcases lt_or_ge n L with hn | hn
  · rw [TreeAut.prependWord_of_lt (by simpa using hn), List.getElem_ofFn]
    simpa using interleavePower_coe_fin L f ⟨n, hn⟩
  · rw [TreeAut.prependWord_of_le (by simpa using hn), List.length_ofFn]
    set m := n - L
    have hm : n = L + m := (Nat.add_sub_of_le hn).symm
    have hmod : n % L = m % L := by rw [hm, Nat.add_mod_left]
    have hdiv : n / L = 1 + m / L := by rw [hm, Nat.add_div_left m (NeZero.pos L), Nat.add_comm]
    rw [interleavePower_apply, interleavePower_apply, (Fin.ext hmod : ⟨n % L, _⟩ = ⟨m % L, _⟩),
      hdiv, TreeAut.wordDrop_apply]

end Interleaving

/-! ### 2. General `L`-Fold Direct-Power Embedding and Automaton (Remark 1) -/

section DirectPower

variable {Q X : Type*}

/-- Stride-`L` recursive action on finite words `List X` with phase countdown `r : ℕ`. -/
def strideFun (L : ℕ) : TreeAut X → ℕ → List X → List X
  | _, _, [] => []
  | g, 0, x :: w => g.firstLevelPerm x :: strideFun L (g.restrictLetter x) (L - 1) w
  | g, r + 1, x :: w => x :: strideFun L g r w

private theorem strideFun_one (L : ℕ) (r : ℕ) (w : List X) :
    strideFun L (1 : TreeAut X) r w = w := by
  induction w generalizing r with
  | nil => rfl
  | cons x w ih => cases r <;> simp [strideFun, ih]

private theorem strideFun_mul (L : ℕ) (g₁ g₂ : TreeAut X) (r : ℕ) (w : List X) :
    strideFun L (g₁ * g₂) r w = strideFun L g₁ r (strideFun L g₂ r w) := by
  induction w generalizing g₁ g₂ r with
  | nil => rfl
  | cons x w ih => cases r <;> simp [strideFun, ih]

private theorem length_strideFun (L : ℕ) (g : TreeAut X) (r : ℕ) (w : List X) :
    (strideFun L g r w).length = w.length := by
  induction w generalizing g r with
  | nil => rfl
  | cons x w ih => cases r <;> simp [strideFun, ih]

private theorem isPrefix_strideFun (L : ℕ) (g : TreeAut X) (r : ℕ) {v w : List X}
    (h : v <+: w) : strideFun L g r v <+: strideFun L g r w := by
  induction v generalizing g r w with
  | nil => exact List.nil_prefix
  | cons x v ih =>
    rcases w with _ | ⟨y, w⟩; · simp at h
    obtain ⟨rfl, hvw⟩ := List.cons_prefix_cons.mp h
    cases r <;> exact List.cons_prefix_cons.mpr ⟨rfl, ih _ _ hvw⟩

/-- Permutation of `List X` induced by `strideFun L g r`. -/
def stridePerm (L : ℕ) (g : TreeAut X) (r : ℕ) : Equiv.Perm (List X) where
  toFun := strideFun L g r
  invFun := strideFun L g⁻¹ r
  left_inv w := by rw [← strideFun_mul, inv_mul_cancel, strideFun_one]
  right_inv w := by rw [← strideFun_mul, mul_inv_cancel, strideFun_one]

/-- Rooted tree automorphism induced by `strideFun L g r` at phase countdown `r : ℕ`. -/
def strideAut (L : ℕ) (g : TreeAut X) (r : ℕ) : TreeAut X :=
  ⟨stridePerm L g r, by exact length_strideFun L g r,
    by exact fun {_ _} h ↦ isPrefix_strideFun L g r h⟩

/-- Evaluation of `strideAut L g r` on `w` unfolds to `strideFun L g r w`. -/
@[simp, grind =] theorem strideAut_apply (L : ℕ) (g : TreeAut X) (r : ℕ) (w : List X) :
    strideAut L g r w = strideFun L g r w := rfl

private theorem strideAut_zero_eq_wreathMk (L : ℕ) (g : TreeAut X) :
    strideAut L g 0 =
      TreeAut.wreathMk g.firstLevelPerm (fun x ↦ strideAut L (g.restrictLetter x) (L - 1)) := by
  ext1 w; cases w <;> rfl

private theorem strideAut_succ_eq_wreathMk (L : ℕ) (g : TreeAut X) (r : ℕ) :
    strideAut L g (r + 1) = TreeAut.wreathMk 1 (fun _ ↦ strideAut L g r) := by
  ext1 w; cases w <;> rfl

private theorem strideFun_comm (L : ℕ) (g₁ g₂ : TreeAut X) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < L) (hr₂ : r₂ < L) (hne : r₁ ≠ r₂) (w : List X) :
    strideFun L g₁ r₁ (strideFun L g₂ r₂ w) = strideFun L g₂ r₂ (strideFun L g₁ r₁ w) := by
  induction w generalizing g₁ g₂ r₁ r₂ with
  | nil => rfl
  | cons x w ih =>
    rcases r₁ with _ | r₁ <;> rcases r₂ with _ | r₂
    · exact absurd rfl hne
    · simp only [strideFun]; exact congrArg (_ :: ·) (ih _ _ (by omega) (by omega) (by omega))
    · simp only [strideFun]; exact congrArg (_ :: ·) (ih _ _ (by omega) (by omega) (by omega))
    · simp only [strideFun]; exact congrArg (_ :: ·) (ih _ _ (by omega) (by omega) (by omega))

private theorem getElem_strideFun_of_mod_ne (L : ℕ) (g : TreeAut X) {r : ℕ}
    (hr : r < L) (v : List X) (i : ℕ) (hi : i < (strideFun L g r v).length) (hmod : i % L ≠ r) :
    (strideFun L g r v)[i] = v[i]'(by rwa [length_strideFun] at hi) := by
  have hL : 0 < L := by omega
  induction v generalizing g r i with
  | nil => simp [strideFun] at hi
  | cons x v ih =>
    rcases i with _ | i
    · rcases r with _ | r
      · exact absurd (Nat.zero_mod L) hmod
      · rfl
    · rcases r with _ | r
      · refine ih (g.restrictLetter x) (by omega) i
          (Nat.lt_of_succ_lt_succ (by simpa [strideFun] using hi)) fun h ↦ hmod ?_
        have hdiv := Nat.div_add_mod i L
        have hi1 : i + 1 = L * (i / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hi1, Nat.mul_mod_right]
      · refine ih g (by omega) i
          (Nat.lt_of_succ_lt_succ (by simpa [strideFun] using hi)) fun h ↦ hmod ?_
        have hdiv := Nat.div_add_mod i L
        rw [(by omega : i + 1 = L * (i / L) + (r + 1)), Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt hr]

private theorem strideAut_ofFn_ge (L : ℕ) (g : TreeAut X) {m r : ℕ} (hmr : m ≤ r)
    (x : Fin m → X) :
    strideAut L g r (List.ofFn x) = List.ofFn x ∧
      (strideAut L g r).restrict (List.ofFn x) = strideAut L g (r - m) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨happ, hres⟩ := ih (r := r') (by omega) (fun i ↦ x i.succ)
    rw [List.ofFn_succ, strideAut_succ_eq_wreathMk, TreeAut.wreathMk_cons, TreeAut.restrict_cons,
      TreeAut.restrictLetter_wreathMk, happ, hres]
    exact ⟨rfl, by rw [Nat.succ_sub_succ_eq_sub]⟩

private theorem strideAut_ofFn_le (L : ℕ) (g : TreeAut X) :
    ∀ {m : ℕ} (_hm : m ≤ L) (j : Fin m) (x : Fin m → X),
      strideAut L g j.1 (List.ofFn x) =
          List.ofFn (Function.update x j (g.firstLevelPerm (x j))) ∧
        (strideAut L g j.1).restrict (List.ofFn x) =
          strideAut L (g.restrictLetter (x j)) (L - (m - j.1))
  | 0, _, j, _ => j.elim0
  | m + 1, hm, j, x => by
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · obtain ⟨happ, hres⟩ :=
        strideAut_ofFn_ge L (g.restrictLetter (x 0)) (m := m) (r := L - 1) (by omega)
          (fun k ↦ x k.succ)
      change strideAut L g 0 (x 0 :: List.ofFn fun k ↦ x k.succ) = _ ∧
        (strideAut L g 0).restrict (x 0 :: List.ofFn fun k ↦ x k.succ) = _
      rw [strideAut_zero_eq_wreathMk, TreeAut.wreathMk_cons, TreeAut.restrict_cons,
        TreeAut.restrictLetter_wreathMk, happ, hres, Fin.val_zero, Nat.sub_zero]
      refine ⟨?_, congrArg (strideAut L (g.restrictLetter (x 0))) (by omega)⟩
      rw [List.ofFn_succ, Function.update_self]
      exact congrArg (g.firstLevelPerm (x 0) :: ·)
        (congrArg List.ofFn (funext fun k ↦ (Function.update_of_ne (Fin.succ_ne_zero k) _ _).symm))
    · obtain ⟨happ, hres⟩ := strideAut_ofFn_le L g (by omega) i (fun k ↦ x k.succ)
      change strideAut L g (i.1 + 1) (x 0 :: List.ofFn fun k ↦ x k.succ) = _ ∧
        (strideAut L g (i.1 + 1)).restrict (x 0 :: List.ofFn fun k ↦ x k.succ) = _
      rw [strideAut_succ_eq_wreathMk, TreeAut.wreathMk_cons, TreeAut.restrict_cons,
        TreeAut.restrictLetter_wreathMk, Equiv.Perm.one_apply, happ, hres, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub]
      refine ⟨?_, rfl⟩
      rw [List.ofFn_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      refine congrArg (x 0 :: ·) (congrArg List.ofFn (funext fun k ↦ ?_))
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki, Function.update_of_ne ((Fin.succ_injective m).ne hki)]

private theorem strideAut_ofFn_fin (L : ℕ) (g : TreeAut X) (j : Fin L) (x : Fin L → X) :
    strideAut L g j.1 (List.ofFn x) =
        List.ofFn (Function.update x j (g.firstLevelPerm (x j))) ∧
      (strideAut L g j.1).restrict (List.ofFn x) =
        strideAut L (g.restrictLetter (x j)) j.1 := by
  obtain ⟨happ, hres⟩ := strideAut_ofFn_le L g (le_refl L) j x
  rw [(by omega : L - (L - j.1) = j.1)] at hres
  exact ⟨happ, hres⟩

/-- Canonical stride-`L` group embedding `TreeAut X →* TreeAut X` into coordinate `j : Fin L`
of the `L`-fold interleaved word tree. -/
def embedDirectPower (L : ℕ) (j : Fin L) : TreeAut X →* TreeAut X where
  toFun g := strideAut L g j.1
  map_one' := by exact TreeAut.ext (strideFun_one L j.1)
  map_mul' g₁ g₂ := by exact TreeAut.ext (strideFun_mul L g₁ g₂ j.1)

/-- Definitional unfolding of `embedDirectPower L j g` as `strideAut L g j.1`. -/
theorem embedDirectPower_apply_eq_strideAut (L : ℕ) (j : Fin L) (g : TreeAut X) :
    embedDirectPower L j g = strideAut L g j.1 := rfl

/-- First-level permutation of `embedDirectPower L j g`: `g.firstLevelPerm` when `j.1 = 0`, and
`1` otherwise. -/
@[simp, grind =] theorem firstLevelPerm_embedDirectPower (L : ℕ) (j : Fin L)
    (g : TreeAut X) :
    (embedDirectPower L j g).firstLevelPerm = if j.1 = 0 then g.firstLevelPerm else 1 := by
  rw [embedDirectPower_apply_eq_strideAut]
  rcases j with ⟨_ | r, hr⟩
  · rw [strideAut_zero_eq_wreathMk, TreeAut.firstLevelPerm_wreathMk]; simp
  · rw [strideAut_succ_eq_wreathMk, TreeAut.firstLevelPerm_wreathMk]; simp

/-- Single-letter section of `embedDirectPower L j g` at `x : X`. -/
@[simp, grind =] theorem restrictLetter_embedDirectPower (L : ℕ) (j : Fin L)
    (g : TreeAut X) (x : X) :
    (embedDirectPower L j g).restrictLetter x =
      if _ : j.1 = 0 then
        embedDirectPower L ⟨L - 1, Nat.sub_lt j.pos Nat.one_pos⟩ (g.restrictLetter x)
      else
        embedDirectPower L ⟨j.1 - 1, by omega⟩ g := by
  rw [embedDirectPower_apply_eq_strideAut]
  rcases j with ⟨_ | r, hr⟩
  · rw [strideAut_zero_eq_wreathMk, TreeAut.restrictLetter_wreathMk]; simp; rfl
  · rw [strideAut_succ_eq_wreathMk, TreeAut.restrictLetter_wreathMk]; simp; rfl

/-- Distinct coordinate embeddings `embedDirectPower L j₁` and `embedDirectPower L j₂` commute
elementwise in `TreeAut X`. -/
theorem commute_embedDirectPower (L : ℕ) {j₁ j₂ : Fin L} (hne : j₁ ≠ j₂)
    (g₁ g₂ : TreeAut X) :
    Commute (embedDirectPower L j₁ g₁) (embedDirectPower L j₂ g₂) := by
  change embedDirectPower L j₁ g₁ * embedDirectPower L j₂ g₂ =
    embedDirectPower L j₂ g₂ * embedDirectPower L j₁ g₁
  ext1 w
  simp only [TreeAut.mul_apply, embedDirectPower_apply_eq_strideAut, strideAut_apply]
  exact strideFun_comm L g₁ g₂ j₁.2 j₂.2 (Fin.val_ne_of_ne hne) w

/-- Position-modulo-`L` invariance: `embedDirectPower L j g` leaves every infinite-word
coordinate `n` with `n % L ≠ j.1` unchanged. -/
theorem embedDirectPower_smul_apply_of_mod_ne (L : ℕ) (j : Fin L) (g : TreeAut X)
    (w : ℕ → X) {n : ℕ} (hmod : n % L ≠ j.1) :
    (embedDirectPower L j g • w) n = w n := by
  apply Option.some.inj
  have hlhs : (TreeAut.wordPrefix (embedDirectPower L j g • w) (n + 1))[n]? =
      some ((embedDirectPower L j g • w) n) := by
    rw [List.getElem?_eq_getElem (by simp), TreeAut.getElem_wordPrefix]
  have hrhs : (TreeAut.wordPrefix w (n + 1))[n]? = some (w n) := by
    rw [List.getElem?_eq_getElem (by simp), TreeAut.getElem_wordPrefix]
  rw [← hlhs, ← hrhs, TreeAut.wordPrefix_smul, embedDirectPower_apply_eq_strideAut,
    strideAut_apply,
    List.getElem?_eq_getElem (by rw [length_strideFun, TreeAut.length_wordPrefix]; omega),
    List.getElem?_eq_getElem (by simp)]
  exact congrArg some (getElem_strideFun_of_mod_ne L g j.2 (TreeAut.wordPrefix w (n + 1)) n
    (by rw [length_strideFun, TreeAut.length_wordPrefix]; omega) hmod)

private theorem wordDrop_one_smul (g : TreeAut X) (u : ℕ → X) :
    TreeAut.wordDrop (g • u) 1 = g.restrictLetter (u 0) • TreeAut.wordDrop u 1 := by
  rw [TreeAut.wordDrop_smul, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero, List.nil_append,
    TreeAut.restrict_singleton]

private theorem smul_zero_eq_firstLevelPerm (g : TreeAut X) (u : ℕ → X) :
    (g • u) 0 = g.firstLevelPerm (u 0) := by
  rw [TreeAut.smul_infWord_apply, TreeAut.wordPrefix_zero, TreeAut.restrict_nil]

/-- Exact action of `embedDirectPower L j g` on an `L`-fold interleaved infinite word: it applies
`g` to the `j`-th stream `f j` and leaves all other streams `f i` (`i ≠ j`) untouched. -/
@[simp, grind =] theorem embedDirectPower_smul_interleavePower (L : ℕ) [NeZero L] (j : Fin L)
    (g : TreeAut X) (f : Fin L → ℕ → X) :
    embedDirectPower L j g • interleavePower L f =
      interleavePower L (Function.update f j (g • f j)) := by
  suffices hblock : ∀ (k : ℕ) (h : TreeAut X) (u : Fin L → ℕ → X) (i : Fin L),
      (embedDirectPower L j h • interleavePower L u) (k * L + i.1) =
        Function.update u j (h • u j) i k by
    funext n
    have hn : (n / L) * L + (⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ : Fin L).1 = n := by
      change (n / L) * L + n % L = n; rw [Nat.mul_comm, Nat.div_add_mod]
    rw [← hn, hblock (n / L) g f ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩, interleavePower_mul_add]
  intro k
  induction k with
  | zero =>
    intro h u i
    obtain ⟨happ, _⟩ := strideAut_ofFn_fin L h j (fun r ↦ u r 0)
    rw [interleavePower_eq_prependWord L u, TreeAut.smul_prependWord,
      embedDirectPower_apply_eq_strideAut, happ, Nat.zero_mul, Nat.zero_add,
      TreeAut.prependWord_of_lt (by simp), List.getElem_ofFn]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self, Function.update_self, smul_zero_eq_firstLevelPerm]
    · simp [Function.update_of_ne hij]
  | succ k ih =>
    intro h u i
    obtain ⟨happ, hres⟩ := strideAut_ofFn_fin L h j (fun r ↦ u r 0)
    rw [interleavePower_eq_prependWord L u, TreeAut.smul_prependWord,
      embedDirectPower_apply_eq_strideAut]
    have hge : (strideAut L h j.1 (List.ofFn fun r ↦ u r 0)).length ≤ (k + 1) * L + i.1 := by
      rw [happ, List.length_ofFn, Nat.succ_mul]; omega
    rw [TreeAut.prependWord_of_le hge, happ, List.length_ofFn, hres,
      show (k + 1) * L + i.1 - L = k * L + i.1 by rw [Nat.succ_mul, Nat.add_right_comm]; simp,
      ← embedDirectPower_apply_eq_strideAut,
      ih (h.restrictLetter (u j 0)) (fun r ↦ TreeAut.wordDrop (u r) 1) i]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self, ← wordDrop_one_smul,
        TreeAut.wordDrop_apply, Nat.add_comm 1 k]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij, TreeAut.wordDrop_apply,
        Nat.add_comm 1 k]

/-- For every `L : ℕ` and `j : Fin L`, `embedDirectPower L j` is injective. -/
theorem injective_embedDirectPower (L : ℕ) (j : Fin L) :
    Function.Injective (embedDirectPower (X := X) L j) := fun g₁ g₂ h ↦
  eq_of_smul_eq_smul fun u : ℕ → X ↦ by
    have : NeZero L := ⟨j.pos.ne'⟩
    have hsmul := congrArg (· • interleavePower L (fun _ : Fin L ↦ u)) h
    rw [embedDirectPower_smul_interleavePower, embedDirectPower_smul_interleavePower] at hsmul
    exact funext fun k ↦ by simpa using congrFun hsmul (k * L + j.1)

/-- Repaired `L`-fold direct-power invertible Mealy automaton over the unchanged alphabet `X` and
state set `Q × Fin L`: states `(q, 0)` apply `M.output q` and step to `(M.step q x, L - 1)`, while
states `(q, j)` with `j ≠ 0` output `1` and count down to `(q, j - 1)` without advancing `q`. -/
def directPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] :
    TreeAut.MealyAutomaton (Q × Fin L) X where
  output p := if p.2.1 = 0 then M.output p.1 else 1
  step p x :=
    if _ : p.2.1 = 0 then (M.step p.1 x, ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)
    else (p.1, ⟨p.2.1 - 1, by omega⟩)

/-- Definitional unfolding of `directPowerAutomaton M L`. -/
theorem directPowerAutomaton_def (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] :
    directPowerAutomaton M L =
      ⟨fun p ↦ if p.2.1 = 0 then M.output p.1 else 1,
        fun p x ↦ if _ : p.2.1 = 0 then
          (M.step p.1 x, ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)
        else (p.1, ⟨p.2.1 - 1, by omega⟩)⟩ := rfl

/-- Output permutation of `directPowerAutomaton M L` at `(q, j)`. -/
@[simp, grind =] theorem output_directPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) :
    (directPowerAutomaton M L).output (q, j) = if j.1 = 0 then M.output q else 1 := rfl

/-- Single-letter state transition of `directPowerAutomaton M L` at `(q, j)` and `x`. -/
@[simp, grind =] theorem step_directPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) (x : X) :
    (directPowerAutomaton M L).step (q, j) x =
      if _ : j.1 = 0 then (M.step q x, ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)
      else (q, ⟨j.1 - 1, by omega⟩) := rfl

/-- State `(q, j)` of `directPowerAutomaton M L` induces `embedDirectPower L j (M.toTreeAut q)`. -/
@[simp, grind =] theorem toTreeAut_directPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) :
    (directPowerAutomaton M L).toTreeAut (q, j) = embedDirectPower L j (M.toTreeAut q) := by
  symm
  refine (directPowerAutomaton M L).eq_toTreeAut_of_wreathMk
    (g := fun p ↦ embedDirectPower L p.2 (M.toTreeAut p.1)) (fun ⟨s, i⟩ ↦ ?_) (q, j)
  conv_lhs => rw [← TreeAut.wreathMk_firstLevelPerm_restrictLetter
    (embedDirectPower L i (M.toTreeAut s))]
  congr 1; · simp
  funext x; by_cases hi : i.1 = 0 <;> simp [hi]

/-- Action of state `(q, j)` of `directPowerAutomaton M L` on an `L`-fold interleaved word. -/
@[grind =] theorem toTreeAut_directPowerAutomaton_smul_interleavePower
    (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] (q : Q) (j : Fin L) (f : Fin L → ℕ → X) :
    (directPowerAutomaton M L).toTreeAut (q, j) • interleavePower L f =
      interleavePower L (Function.update f j (M.toTreeAut q • f j)) := by
  rw [toTreeAut_directPowerAutomaton, embedDirectPower_smul_interleavePower]

/-- Position-modulo-`L` invariance on `directPowerAutomaton M L`: state `(q, j)` fixes all
positions `n` with `n % L ≠ j.1`. -/
theorem toTreeAut_directPowerAutomaton_smul_apply_of_mod_ne (M : TreeAut.MealyAutomaton Q X)
    (L : ℕ) [NeZero L] (q : Q) (j : Fin L) (w : ℕ → X) {n : ℕ} (hmod : n % L ≠ j.1) :
    ((directPowerAutomaton M L).toTreeAut (q, j) • w) n = w n := by
  rw [toTreeAut_directPowerAutomaton]
  exact embedDirectPower_smul_apply_of_mod_ne L j (M.toTreeAut q) w hmod

/-- State-set cardinality of `directPowerAutomaton M L` is `Nat.card Q * L`. -/
@[grind =] theorem natCard_state_directPowerAutomaton (Q : Type*) (L : ℕ) :
    Nat.card (Q × Fin L) = Nat.card Q * L := by rw [Nat.card_prod, Nat.card_fin]

private theorem commute_embedDirectPower_listProd (L : ℕ) {l : List (Fin L)}
    {j : Fin L} (hj : j ∉ l) (g : TreeAut X) (f : Fin L → TreeAut X) :
    Commute (embedDirectPower L j g) ((l.map fun i ↦ embedDirectPower L i (f i)).prod) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i u ih =>
    rw [List.mem_cons, not_or] at hj; rw [List.map_cons, List.prod_cons]
    exact (commute_embedDirectPower L hj.1 g (f i)).mul_right (ih hj.2)

private theorem listProd_embedDirectPower_mul (L : ℕ) {l : List (Fin L)}
    (hl : l.Nodup) (f₁ f₂ : Fin L → TreeAut X) :
    (l.map fun i ↦ embedDirectPower L i (f₁ i * f₂ i)).prod =
      (l.map fun i ↦ embedDirectPower L i (f₁ i)).prod *
        (l.map fun i ↦ embedDirectPower L i (f₂ i)).prod := by
  induction l with
  | nil => simp
  | cons j u ih =>
    obtain ⟨hj, hu⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, map_mul, ih hu]
    have hbc : embedDirectPower L j (f₂ j) * (u.map fun i ↦ embedDirectPower L i (f₁ i)).prod =
        (u.map fun i ↦ embedDirectPower L i (f₁ i)).prod * embedDirectPower L j (f₂ j) :=
      commute_embedDirectPower_listProd L hj (f₂ j) f₁
    simp only [mul_assoc]; rw [← mul_assoc (embedDirectPower L j (f₂ j)), hbc, mul_assoc]

private theorem listProd_embedDirectPower_smul_interleavePower (L : ℕ) [NeZero L]
    {l : List (Fin L)} (hl : l.Nodup) (f : Fin L → TreeAut X) (w : Fin L → ℕ → X) :
    (l.map fun i ↦ embedDirectPower L i (f i)).prod • interleavePower L w =
      interleavePower L (fun j ↦ if j ∈ l then f j • w j else w j) := by
  induction l with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_smul, ih hu, embedDirectPower_smul_interleavePower]
    congr 1; funext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]

private theorem listProd_embedDirectPower_mulSingle (L : ℕ) {l : List (Fin L)}
    (hl : l.Nodup) (j : Fin L) (g : TreeAut X) :
    (l.map fun i ↦ embedDirectPower L i (Pi.mulSingle (M := fun _ ↦ TreeAut X) j g i)).prod =
      if j ∈ l then embedDirectPower L j g else 1 := by
  induction l with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih hu]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]

/-- Product homomorphism `(Fin L → TreeAut X) →* TreeAut X` multiplying the commuting coordinate
embeddings `embedDirectPower L j (f j)` across `j : Fin L`. -/
def embedTupleHom (L : ℕ) : (Fin L → TreeAut X) →* TreeAut X where
  toFun f := ((List.finRange L).map fun j ↦ embedDirectPower L j (f j)).prod
  map_one' := by simp
  map_mul' f₁ f₂ := by exact listProd_embedDirectPower_mul L (List.nodup_finRange L) f₁ f₂

/-- Evaluating `embedTupleHom L f` on `interleavePower L w` acts coordinatewise as
`fun j ↦ f j • w j`. -/
@[simp, grind =] theorem embedTupleHom_smul_interleavePower (L : ℕ) [NeZero L]
    (f : Fin L → TreeAut X) (w : Fin L → ℕ → X) :
    embedTupleHom L f • interleavePower L w = interleavePower L (fun j ↦ f j • w j) := by
  change ((List.finRange L).map fun i ↦ embedDirectPower L i (f i)).prod • interleavePower L w = _
  rw [listProd_embedDirectPower_smul_interleavePower L (List.nodup_finRange L) f w]
  congr 1; funext j; simp [List.mem_finRange]

/-- On `Pi.mulSingle j g`, `embedTupleHom L` reduces to `embedDirectPower L j g`. -/
@[simp, grind =] theorem embedTupleHom_mulSingle (L : ℕ) (j : Fin L) (g : TreeAut X) :
    embedTupleHom L (Pi.mulSingle (M := fun _ ↦ TreeAut X) j g) = embedDirectPower L j g := by
  change ((List.finRange L).map fun i ↦
    embedDirectPower L i (Pi.mulSingle (M := fun _ ↦ TreeAut X) j g i)).prod = _
  rw [listProd_embedDirectPower_mulSingle L (List.nodup_finRange L) j g]
  simp [List.mem_finRange j]

/-- `embedTupleHom L` is injective for every alphabet `X` and `L : ℕ`. -/
theorem injective_embedTupleHom (L : ℕ) :
    Function.Injective (embedTupleHom (X := X) L) := fun _ _ h ↦
  funext fun j ↦ eq_of_smul_eq_smul fun u : ℕ → X ↦ by
    have : NeZero L := ⟨j.pos.ne'⟩
    have hsmul := congrArg (· • interleavePower L (fun _ : Fin L ↦ u)) h
    rw [embedTupleHom_smul_interleavePower, embedTupleHom_smul_interleavePower] at hsmul
    exact funext fun k ↦ by simpa using congrFun hsmul (k * L + j.1)

private theorem embedDirectPower_mem_automatonGroup (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (j : Fin L) {g : TreeAut X} (hg : g ∈ M.automatonGroup) :
    embedDirectPower L j g ∈ (directPowerAutomaton M L).automatonGroup := by
  rw [M.automatonGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx; rw [← toTreeAut_directPowerAutomaton]
    exact (directPowerAutomaton M L).toTreeAut_mem_automatonGroup (q, j)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
  | inv _ _ ihx => rw [map_inv]; exact Subgroup.inv_mem _ ihx

/-- Homomorphism embedding `Fin L → M.automatonGroup` into
`(directPowerAutomaton M L).automatonGroup` via `embedTupleHom L`. -/
def directPowerTupleToAutomatonGroup (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] :
    (Fin L → M.automatonGroup) →* (directPowerAutomaton M L).automatonGroup :=
  (embedTupleHom L |>.comp
    { toFun := fun f j ↦ (f j).1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }).codRestrict
    (directPowerAutomaton M L).automatonGroup
    (by
      intro f
      exact Subgroup.list_prod_mem _ fun y hy ↦ by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        exact embedDirectPower_mem_automatonGroup M L j (f j).2)

/-- Underlying `TreeAut X` value of `directPowerTupleToAutomatonGroup M L f`. -/
@[simp, grind =] theorem coe_directPowerTupleToAutomatonGroup (M : TreeAut.MealyAutomaton Q X)
    (L : ℕ) [NeZero L] (f : Fin L → M.automatonGroup) :
    (directPowerTupleToAutomatonGroup M L f : TreeAut X) = embedTupleHom L (fun j ↦ (f j).1) :=
  rfl

private theorem exists_directPowerTupleToAutomatonGroup_eq (M : TreeAut.MealyAutomaton Q X)
    (L : ℕ) [NeZero L] {g : TreeAut X} (hg : g ∈ (directPowerAutomaton M L).automatonGroup) :
    ∃ f : Fin L → M.automatonGroup, (directPowerTupleToAutomatonGroup M L f : TreeAut X) = g := by
  rw [(directPowerAutomaton M L).automatonGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨q, j⟩, rfl⟩ := hx
    refine ⟨Pi.mulSingle (M := fun _ ↦ M.automatonGroup) j
      ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩, ?_⟩
    rw [coe_directPowerTupleToAutomatonGroup, toTreeAut_directPowerAutomaton]
    have hsingle : (fun i : Fin L ↦ (Pi.mulSingle (M := fun _ ↦ M.automatonGroup) j
        ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩ i).1) =
        Pi.mulSingle (M := fun _ ↦ TreeAut X) j (M.toTreeAut q) := by
      funext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsingle, embedTupleHom_mulSingle]
  | one => exact ⟨1, by simp⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨fx, hfx⟩ := ihx; obtain ⟨fy, hfy⟩ := ihy
    exact ⟨fx * fy, by rw [map_mul, Subgroup.coe_mul, hfx, hfy]⟩
  | inv _ _ ihx =>
    obtain ⟨fx, hfx⟩ := ihx; exact ⟨fx⁻¹, by rw [map_inv, Subgroup.coe_inv, hfx]⟩

private theorem bijective_directPowerTupleToAutomatonGroup (M : TreeAut.MealyAutomaton Q X)
    (L : ℕ) [NeZero L] : Function.Bijective (directPowerTupleToAutomatonGroup M L) := by
  refine ⟨fun f₁ f₂ h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hval := injective_embedTupleHom L (congrArg Subtype.val h)
    exact funext fun j ↦ Subtype.ext (congrFun hval j)
  · obtain ⟨f, hf⟩ := exists_directPowerTupleToAutomatonGroup_eq M L hg
    exact ⟨f, Subtype.ext hf⟩

/-- Unconditional group isomorphism `(directPowerAutomaton M L).automatonGroup ≃*
(Fin L → M.automatonGroup)` for every invertible Mealy automaton `M` and positive exponent `L`. -/
noncomputable def directPowerAutomatonGroupIso (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] :
    (directPowerAutomaton M L).automatonGroup ≃* (Fin L → M.automatonGroup) :=
  (MulEquiv.ofBijective (directPowerTupleToAutomatonGroup M L)
    (by exact bijective_directPowerTupleToAutomatonGroup M L)).symm

/-- Inverse of `directPowerAutomatonGroupIso M L` embeds a tuple `f : Fin L → M.automatonGroup`
via `embedTupleHom L (fun j ↦ (f j).1)`. -/
@[simp, grind =] theorem coe_directPowerAutomatonGroupIso_symm (M : TreeAut.MealyAutomaton Q X)
    (L : ℕ) [NeZero L] (f : Fin L → M.automatonGroup) :
    ((directPowerAutomatonGroupIso M L).symm f : TreeAut X) =
      embedTupleHom L (fun j ↦ (f j).1) := rfl

/-- `directPowerAutomatonGroupIso M L` maps state `(q, j)` to `Pi.mulSingle j ⟨M.toTreeAut q, _⟩`.
-/
@[grind =] theorem directPowerAutomatonGroupIso_toTreeAut (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) :
    directPowerAutomatonGroupIso M L
        ⟨(directPowerAutomaton M L).toTreeAut (q, j),
          (directPowerAutomaton M L).toTreeAut_mem_automatonGroup (q, j)⟩ =
      Pi.mulSingle (M := fun _ ↦ M.automatonGroup) j
        ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩ := by
  apply (directPowerAutomatonGroupIso M L).symm.injective
  rw [MulEquiv.symm_apply_apply]; apply Subtype.ext
  rw [coe_directPowerAutomatonGroupIso_symm, Subgroup.coe_mk, toTreeAut_directPowerAutomaton]
  have hsingle : (fun i : Fin L ↦ (Pi.mulSingle (M := fun _ ↦ M.automatonGroup) j
      ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩ i).1) =
      Pi.mulSingle (M := fun _ ↦ TreeAut X) j (M.toTreeAut q) := by
    funext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsingle, embedTupleHom_mulSingle]

end DirectPower

/-! ### 3. Explicit Direct-Square Automaton, Factor Subgroups, and Group Specializations -/

section DirectSquare

variable {Q X : Type*}

/-- Repaired direct-square invertible Mealy automaton `B` over state set `Q × Bool` and unchanged
alphabet `X`: `(q, false)` (`q_i^1`) outputs `M.output q` and steps to `(M.step q x, true)`, while
`(q, true)` (`q_i^2`) outputs `1` and steps to `(q, false)` without advancing `q`. -/
def directSquareAutomaton (M : TreeAut.MealyAutomaton Q X) :
    TreeAut.MealyAutomaton (Q × Bool) X where
  output p := if p.2 then 1 else M.output p.1
  step p x := if p.2 then (p.1, false) else (M.step p.1 x, true)

/-- Definitional unfolding of `directSquareAutomaton M`. -/
theorem directSquareAutomaton_def (M : TreeAut.MealyAutomaton Q X) :
    directSquareAutomaton M =
      ⟨fun p ↦ if p.2 then 1 else M.output p.1,
        fun p x ↦ if p.2 then (p.1, false) else (M.step p.1 x, true)⟩ := rfl

/-- Output permutation of `directSquareAutomaton M` at `(q, false)` (`q_i^1`) is `M.output q`. -/
@[simp, grind =] theorem output_directSquareAutomaton_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) : (directSquareAutomaton M).output (q, false) = M.output q := rfl

/-- Output permutation of `directSquareAutomaton M` at `(q, true)` (`q_i^2`) is `1`. -/
@[simp, grind =] theorem output_directSquareAutomaton_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) : (directSquareAutomaton M).output (q, true) = 1 := rfl

/-- Transition of `directSquareAutomaton M` from `(q, false)` on `x` is `(M.step q x, true)`. -/
@[simp, grind =] theorem step_directSquareAutomaton_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) (x : X) : (directSquareAutomaton M).step (q, false) x = (M.step q x, true) := rfl

/-- Transition of `directSquareAutomaton M` from `(q, true)` on `x` is `(q, false)`. -/
@[simp, grind =] theorem step_directSquareAutomaton_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) (x : X) : (directSquareAutomaton M).step (q, true) x = (q, false) := rfl

/-- State-set cardinality of `directSquareAutomaton M` is `Nat.card Q * 2`. -/
@[grind =] theorem natCard_state_directSquareAutomaton (Q : Type*) :
    Nat.card (Q × Bool) = Nat.card Q * 2 := by rw [Nat.card_prod]; simp

/-- State `(q, b)` of `directSquareAutomaton M` induces `embedDirectPower 2` at coordinate
`if b then 1 else 0`. -/
theorem toTreeAut_directSquareAutomaton (M : TreeAut.MealyAutomaton Q X) (q : Q) (b : Bool) :
    (directSquareAutomaton M).toTreeAut (q, b) =
      embedDirectPower 2 (if b then 1 else 0) (M.toTreeAut q) := by
  symm
  refine (directSquareAutomaton M).eq_toTreeAut_of_wreathMk
    (g := fun p ↦ embedDirectPower 2 (if p.2 then 1 else 0) (M.toTreeAut p.1))
    (fun ⟨s, c⟩ ↦ ?_) (q, b)
  cases c with
  | false =>
    change embedDirectPower 2 0 (M.toTreeAut s) =
      TreeAut.wreathMk (M.output s) fun x ↦ embedDirectPower 2 1 (M.toTreeAut (M.step s x))
    conv_lhs => rw [← TreeAut.wreathMk_firstLevelPerm_restrictLetter
      (embedDirectPower 2 0 (M.toTreeAut s))]
    congr 1; funext x; simp
  | true =>
    change embedDirectPower 2 1 (M.toTreeAut s) =
      TreeAut.wreathMk 1 fun _ ↦ embedDirectPower 2 0 (M.toTreeAut s)
    conv_lhs => rw [← TreeAut.wreathMk_firstLevelPerm_restrictLetter
      (embedDirectPower 2 1 (M.toTreeAut s))]
    rfl

/-- State `(q, false)` (`q_i^1`) induces `embedDirectPower 2 0 (M.toTreeAut q)`. -/
@[simp, grind =] theorem toTreeAut_directSquareAutomaton_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    (directSquareAutomaton M).toTreeAut (q, false) = embedDirectPower 2 0 (M.toTreeAut q) :=
  toTreeAut_directSquareAutomaton M q false

/-- State `(q, true)` (`q_i^2`) induces `embedDirectPower 2 1 (M.toTreeAut q)`. -/
@[simp, grind =] theorem toTreeAut_directSquareAutomaton_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    (directSquareAutomaton M).toTreeAut (q, true) = embedDirectPower 2 1 (M.toTreeAut q) :=
  toTreeAut_directSquareAutomaton M q true

/-- First-factor action on interleaved infinite words: `(q, false)` (`q_i^1`) acts on the even
stream `a` and leaves `b` unchanged (`q_i^1(a × b) = q_i(a) × b`). -/
@[grind =] theorem toTreeAut_directSquareAutomaton_false_smul_interleaveInfWord
    (M : TreeAut.MealyAutomaton Q X) (q : Q) (a b : ℕ → X) :
    (directSquareAutomaton M).toTreeAut (q, false) • interleaveInfWord a b =
      interleaveInfWord (M.toTreeAut q • a) b := by
  rw [← interleavePower_two_eq_interleaveInfWord a b,
    ← interleavePower_two_eq_interleaveInfWord (M.toTreeAut q • a) b,
    toTreeAut_directSquareAutomaton_false, embedDirectPower_smul_interleavePower]
  congr 1; funext i; fin_cases i <;> rfl

/-- Second-factor action on interleaved infinite words: `(q, true)` (`q_i^2`) leaves `a` unchanged
and acts on the odd stream `b` (`q_i^2(a × b) = a × q_i(b)`). -/
@[grind =] theorem toTreeAut_directSquareAutomaton_true_smul_interleaveInfWord
    (M : TreeAut.MealyAutomaton Q X) (q : Q) (a b : ℕ → X) :
    (directSquareAutomaton M).toTreeAut (q, true) • interleaveInfWord a b =
      interleaveInfWord a (M.toTreeAut q • b) := by
  rw [← interleavePower_two_eq_interleaveInfWord a b,
    ← interleavePower_two_eq_interleaveInfWord a (M.toTreeAut q • b),
    toTreeAut_directSquareAutomaton_true, embedDirectPower_smul_interleavePower]
  congr 1; funext i; fin_cases i <;> rfl

/-- Parity support of `q_i^1`: `(q, false)` fixes all odd 0-based coordinates `2 * k + 1`
(1-based even positions). -/
@[grind =] theorem toTreeAut_directSquareAutomaton_false_smul_two_mul_add_one
    (M : TreeAut.MealyAutomaton Q X) (q : Q) (w : ℕ → X) (k : ℕ) :
    ((directSquareAutomaton M).toTreeAut (q, false) • w) (2 * k + 1) = w (2 * k + 1) := by
  rw [toTreeAut_directSquareAutomaton_false]
  exact embedDirectPower_smul_apply_of_mod_ne 2 0 (M.toTreeAut q) w (by omega)

/-- Parity support of `q_i^2`: `(q, true)` fixes all even 0-based coordinates `2 * k`
(1-based odd positions). -/
@[grind =] theorem toTreeAut_directSquareAutomaton_true_smul_two_mul
    (M : TreeAut.MealyAutomaton Q X) (q : Q) (w : ℕ → X) (k : ℕ) :
    ((directSquareAutomaton M).toTreeAut (q, true) • w) (2 * k) = w (2 * k) := by
  rw [toTreeAut_directSquareAutomaton_true]
  exact embedDirectPower_smul_apply_of_mod_ne 2 1 (M.toTreeAut q) w (by omega)

/-- Cross-factor state commutativity: `q_i^1` and `q_j^2` commute in `TreeAut X` for all
`q₁, q₂ : Q`. -/
theorem commute_toTreeAut_directSquareAutomaton (M : TreeAut.MealyAutomaton Q X) (q₁ q₂ : Q) :
    Commute ((directSquareAutomaton M).toTreeAut (q₁, false))
      ((directSquareAutomaton M).toTreeAut (q₂, true)) := by
  rw [toTreeAut_directSquareAutomaton_false, toTreeAut_directSquareAutomaton_true]
  exact commute_embedDirectPower 2 (by decide) (M.toTreeAut q₁) (M.toTreeAut q₂)

/-- At `L = 2`, `directSquareAutomaton M` and `directPowerAutomaton M 2` have identical state
sets in `TreeAut X`. -/
theorem stateSet_directSquareAutomaton_eq_directPowerAutomaton_two
    (M : TreeAut.MealyAutomaton Q X) :
    (directSquareAutomaton M).stateSet = (directPowerAutomaton M 2).stateSet := by
  ext g; simp only [TreeAut.MealyAutomaton.mem_stateSet_iff, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, false | true, rfl⟩
    · exact ⟨q, 0, by simp⟩
    · exact ⟨q, 1, by simp⟩
  · rintro ⟨q, j, rfl⟩
    fin_cases j
    · exact ⟨q, false, by simp⟩
    · exact ⟨q, true, by simp⟩

/-- At `L = 2`, `directSquareAutomaton M` and `directPowerAutomaton M 2` generate the exact same
automaton subgroup of `TreeAut X`. -/
theorem automatonGroup_directSquareAutomaton_eq_directPowerAutomaton_two
    (M : TreeAut.MealyAutomaton Q X) :
    (directSquareAutomaton M).automatonGroup = (directPowerAutomaton M 2).automatonGroup := by
  rw [(directSquareAutomaton M).automatonGroup_def,
    (directPowerAutomaton M 2).automatonGroup_def,
    stateSet_directSquareAutomaton_eq_directPowerAutomaton_two]

/-- Canonical multiplicative equivalence `(Fin 2 → G) ≃* G × G`. -/
def finTwoArrowMulEquivProd (G : Type*) [Mul G] : (Fin 2 → G) ≃* G × G where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl
  map_mul' _ _ := rfl

/-- Unconditional direct-square group isomorphism
`(directSquareAutomaton M).automatonGroup ≃* M.automatonGroup × M.automatonGroup`. -/
noncomputable def directSquareAutomatonGroupIso (M : TreeAut.MealyAutomaton Q X) :
    (directSquareAutomaton M).automatonGroup ≃* M.automatonGroup × M.automatonGroup :=
  (MulEquiv.subgroupCongr
      (automatonGroup_directSquareAutomaton_eq_directPowerAutomaton_two M)).trans
    ((directPowerAutomatonGroupIso M 2).trans (finTwoArrowMulEquivProd M.automatonGroup))

/-- Inverse of `directSquareAutomatonGroupIso M` embeds `(g₁, g₂)` as
`embedDirectPower 2 0 g₁.1 * embedDirectPower 2 1 g₂.1`. -/
@[simp, grind =] theorem coe_directSquareAutomatonGroupIso_symm (M : TreeAut.MealyAutomaton Q X)
    (p : M.automatonGroup × M.automatonGroup) :
    ((directSquareAutomatonGroupIso M).symm p : TreeAut X) =
      embedDirectPower 2 0 p.1.1 * embedDirectPower 2 1 p.2.1 := by
  change ((directPowerAutomatonGroupIso M 2).symm ![p.1, p.2] : TreeAut X) = _
  rw [coe_directPowerAutomatonGroupIso_symm]
  change ((List.finRange 2).map fun j ↦ embedDirectPower 2 j (![p.1, p.2] j).1).prod = _
  rw [(by decide : List.finRange 2 = [0, 1])]; simp

/-- `directSquareAutomatonGroupIso M` sends `(q, false)` to `(⟨M.toTreeAut q, _⟩, 1)`. -/
@[grind =] theorem directSquareAutomatonGroupIso_toTreeAut_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    directSquareAutomatonGroupIso M
        ⟨(directSquareAutomaton M).toTreeAut (q, false),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, false)⟩ =
      (⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩, 1) := by
  apply (directSquareAutomatonGroupIso M).symm.injective
  rw [MulEquiv.symm_apply_apply]; apply Subtype.ext; simp

/-- `directSquareAutomatonGroupIso M` sends `(q, true)` to `(1, ⟨M.toTreeAut q, _⟩)`. -/
@[grind =] theorem directSquareAutomatonGroupIso_toTreeAut_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    directSquareAutomatonGroupIso M
        ⟨(directSquareAutomaton M).toTreeAut (q, true),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, true)⟩ =
      (1, ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩) := by
  apply (directSquareAutomatonGroupIso M).symm.injective
  rw [MulEquiv.symm_apply_apply]; apply Subtype.ext; simp

/-- First factor subgroup `G₁ = ⟨q_1^1, …, q_n^1⟩ ≤ G_B` generated by `(q, false)` (`q : Q`). -/
def firstFactorSubgroup (M : TreeAut.MealyAutomaton Q X) :
    Subgroup (directSquareAutomaton M).automatonGroup :=
  Subgroup.closure (Set.range fun q : Q ↦
    ⟨(directSquareAutomaton M).toTreeAut (q, false),
      (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, false)⟩)

/-- Definitional unfolding of `firstFactorSubgroup M`. -/
theorem firstFactorSubgroup_def (M : TreeAut.MealyAutomaton Q X) :
    firstFactorSubgroup M =
      Subgroup.closure (Set.range fun q : Q ↦
        ⟨(directSquareAutomaton M).toTreeAut (q, false),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, false)⟩) := rfl

/-- Second factor subgroup `G₂ = ⟨q_1^2, …, q_n^2⟩ ≤ G_B` generated by `(q, true)` (`q : Q`). -/
def secondFactorSubgroup (M : TreeAut.MealyAutomaton Q X) :
    Subgroup (directSquareAutomaton M).automatonGroup :=
  Subgroup.closure (Set.range fun q : Q ↦
    ⟨(directSquareAutomaton M).toTreeAut (q, true),
      (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, true)⟩)

/-- Definitional unfolding of `secondFactorSubgroup M`. -/
theorem secondFactorSubgroup_def (M : TreeAut.MealyAutomaton Q X) :
    secondFactorSubgroup M =
      Subgroup.closure (Set.range fun q : Q ↦
        ⟨(directSquareAutomaton M).toTreeAut (q, true),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, true)⟩) := rfl

private theorem inl_mem_firstFactorSubgroup (M : TreeAut.MealyAutomaton Q X)
    (g : M.automatonGroup) :
    (directSquareAutomatonGroupIso M).symm (g, 1) ∈ firstFactorSubgroup M := by
  have hle : M.automatonGroup ≤
      ((firstFactorSubgroup M).map (directSquareAutomaton M).automatonGroup.subtype).comap
        (embedDirectPower 2 0) := by
    rw [M.automatonGroup_def, Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨(directSquareAutomaton M).toTreeAut (q, false),
        (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, false)⟩,
      Subgroup.subset_closure ⟨q, rfl⟩, toTreeAut_directSquareAutomaton_false M q⟩
  obtain ⟨y, hy, hycoe⟩ := hle g.2
  have heq : (directSquareAutomatonGroupIso M).symm (g, 1) = y := Subtype.ext (by
    rw [coe_directSquareAutomatonGroupIso_symm, Subgroup.coe_one, map_one, mul_one]
    exact hycoe.symm)
  rwa [heq]

private theorem inr_mem_secondFactorSubgroup (M : TreeAut.MealyAutomaton Q X)
    (g : M.automatonGroup) :
    (directSquareAutomatonGroupIso M).symm (1, g) ∈ secondFactorSubgroup M := by
  have hle : M.automatonGroup ≤
      ((secondFactorSubgroup M).map (directSquareAutomaton M).automatonGroup.subtype).comap
        (embedDirectPower 2 1) := by
    rw [M.automatonGroup_def, Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨(directSquareAutomaton M).toTreeAut (q, true),
        (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, true)⟩,
      Subgroup.subset_closure ⟨q, rfl⟩, toTreeAut_directSquareAutomaton_true M q⟩
  obtain ⟨y, hy, hycoe⟩ := hle g.2
  have heq : (directSquareAutomatonGroupIso M).symm (1, g) = y := Subtype.ext (by
    rw [coe_directSquareAutomatonGroupIso_symm, Subgroup.coe_one, map_one, one_mul]
    exact hycoe.symm)
  rwa [heq]

/-- `firstFactorSubgroup M` equals the kernel of the second-factor projection
`snd ∘ directSquareAutomatonGroupIso M`. -/
theorem firstFactorSubgroup_eq_ker (M : TreeAut.MealyAutomaton Q X) :
    firstFactorSubgroup M =
      ((MonoidHom.snd M.automatonGroup M.automatonGroup).comp
        (directSquareAutomatonGroupIso M).toMonoidHom).ker := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [firstFactorSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    change (directSquareAutomatonGroupIso M _).2 = 1
    rw [directSquareAutomatonGroupIso_toTreeAut_false]
  · change (directSquareAutomatonGroupIso M x).2 = 1 at hx
    have hx_eq :
        x = (directSquareAutomatonGroupIso M).symm ((directSquareAutomatonGroupIso M x).1, 1) :=
      (directSquareAutomatonGroupIso M).injective
        (by rw [MulEquiv.apply_symm_apply]; exact Prod.ext rfl hx)
    rw [hx_eq]
    exact inl_mem_firstFactorSubgroup M (directSquareAutomatonGroupIso M x).1

/-- `secondFactorSubgroup M` equals the kernel of the first-factor projection
`fst ∘ directSquareAutomatonGroupIso M`. -/
theorem secondFactorSubgroup_eq_ker (M : TreeAut.MealyAutomaton Q X) :
    secondFactorSubgroup M =
      ((MonoidHom.fst M.automatonGroup M.automatonGroup).comp
        (directSquareAutomatonGroupIso M).toMonoidHom).ker := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [secondFactorSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    change (directSquareAutomatonGroupIso M _).1 = 1
    rw [directSquareAutomatonGroupIso_toTreeAut_true]
  · change (directSquareAutomatonGroupIso M x).1 = 1 at hx
    have hx_eq :
        x = (directSquareAutomatonGroupIso M).symm (1, (directSquareAutomatonGroupIso M x).2) :=
      (directSquareAutomatonGroupIso M).injective
        (by rw [MulEquiv.apply_symm_apply]; exact Prod.ext hx rfl)
    rw [hx_eq]
    exact inr_mem_secondFactorSubgroup M (directSquareAutomatonGroupIso M x).2

/-- Membership in `firstFactorSubgroup M` holds iff the second direct-product coordinate is `1`. -/
@[simp, grind =] theorem mem_firstFactorSubgroup_iff (M : TreeAut.MealyAutomaton Q X)
    {x : (directSquareAutomaton M).automatonGroup} :
    x ∈ firstFactorSubgroup M ↔ (directSquareAutomatonGroupIso M x).2 = 1 := by
  rw [firstFactorSubgroup_eq_ker]; rfl

/-- Membership in `secondFactorSubgroup M` holds iff the first direct-product coordinate is `1`. -/
@[simp, grind =] theorem mem_secondFactorSubgroup_iff (M : TreeAut.MealyAutomaton Q X)
    {x : (directSquareAutomaton M).automatonGroup} :
    x ∈ secondFactorSubgroup M ↔ (directSquareAutomatonGroupIso M x).1 = 1 := by
  rw [secondFactorSubgroup_eq_ker]; rfl

/-- `firstFactorSubgroup M` (`G₁`) is a normal subgroup of
`(directSquareAutomaton M).automatonGroup` (`G_B`). -/
instance normal_firstFactorSubgroup (M : TreeAut.MealyAutomaton Q X) :
    (firstFactorSubgroup M).Normal := by
  rw [firstFactorSubgroup_eq_ker]; exact MonoidHom.normal_ker _

/-- `secondFactorSubgroup M` (`G₂`) is a normal subgroup of
`(directSquareAutomaton M).automatonGroup` (`G_B`). -/
instance normal_secondFactorSubgroup (M : TreeAut.MealyAutomaton Q X) :
    (secondFactorSubgroup M).Normal := by
  rw [secondFactorSubgroup_eq_ker]; exact MonoidHom.normal_ker _

/-- Every element of `firstFactorSubgroup M` (`G₁`) fixes all odd 0-based coordinates `2 * k + 1`
(1-based even positions). -/
theorem smul_two_mul_add_one_of_mem_firstFactorSubgroup (M : TreeAut.MealyAutomaton Q X)
    {x : (directSquareAutomaton M).automatonGroup} (hx : x ∈ firstFactorSubgroup M)
    (w : ℕ → X) (k : ℕ) : ((x : TreeAut X) • w) (2 * k + 1) = w (2 * k + 1) := by
  have hx2 : (directSquareAutomatonGroupIso M x).2 = 1 := (mem_firstFactorSubgroup_iff M).mp hx
  have hcoe : (x : TreeAut X) =
      embedDirectPower 2 0 ((directSquareAutomatonGroupIso M x).1 : TreeAut X) := by
    conv_lhs => rw [← (directSquareAutomatonGroupIso M).symm_apply_apply x]
    rw [coe_directSquareAutomatonGroupIso_symm, hx2, Subgroup.coe_one, map_one, mul_one]
  rw [hcoe]; exact embedDirectPower_smul_apply_of_mod_ne 2 0 _ w (by omega)

/-- Every element of `secondFactorSubgroup M` (`G₂`) fixes all even 0-based coordinates `2 * k`
(1-based odd positions). -/
theorem smul_two_mul_of_mem_secondFactorSubgroup (M : TreeAut.MealyAutomaton Q X)
    {x : (directSquareAutomaton M).automatonGroup} (hx : x ∈ secondFactorSubgroup M)
    (w : ℕ → X) (k : ℕ) : ((x : TreeAut X) • w) (2 * k) = w (2 * k) := by
  have hx1 : (directSquareAutomatonGroupIso M x).1 = 1 := (mem_secondFactorSubgroup_iff M).mp hx
  have hcoe : (x : TreeAut X) =
      embedDirectPower 2 1 ((directSquareAutomatonGroupIso M x).2 : TreeAut X) := by
    conv_lhs => rw [← (directSquareAutomatonGroupIso M).symm_apply_apply x]
    rw [coe_directSquareAutomatonGroupIso_symm, hx1, Subgroup.coe_one, map_one, one_mul]
  rw [hcoe]; exact embedDirectPower_smul_apply_of_mod_ne 2 1 _ w (by omega)

/-- Canonical group isomorphism `φ : G₁ ≃* G` sending `q_i^1 ↦ q_i`. -/
noncomputable def firstFactorSubgroupIso (M : TreeAut.MealyAutomaton Q X) :
    firstFactorSubgroup M ≃* M.automatonGroup where
  toFun x := (directSquareAutomatonGroupIso M x.1).1
  invFun g := ⟨(directSquareAutomatonGroupIso M).symm (g, 1), by simp⟩
  left_inv x := Subtype.ext <| (directSquareAutomatonGroupIso M).injective <| by
    rw [MulEquiv.apply_symm_apply]; exact Prod.ext rfl ((mem_firstFactorSubgroup_iff M).mp x.2).symm
  right_inv g := by simp
  map_mul' x y := by simp

/-- `firstFactorSubgroupIso M` sends generator `(q, false)` (`q_i^1`) to `M.toTreeAut q` (`q_i`).
-/
@[grind =] theorem firstFactorSubgroupIso_toTreeAut_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    firstFactorSubgroupIso M
        ⟨⟨(directSquareAutomaton M).toTreeAut (q, false),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, false)⟩,
          Subgroup.subset_closure ⟨q, rfl⟩⟩ =
      ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩ := by
  change (directSquareAutomatonGroupIso M _).1 = _
  rw [directSquareAutomatonGroupIso_toTreeAut_false]

/-- Canonical group isomorphism `ψ : G₂ ≃* G` sending `q_i^2 ↦ q_i`. -/
noncomputable def secondFactorSubgroupIso (M : TreeAut.MealyAutomaton Q X) :
    secondFactorSubgroup M ≃* M.automatonGroup where
  toFun x := (directSquareAutomatonGroupIso M x.1).2
  invFun g := ⟨(directSquareAutomatonGroupIso M).symm (1, g), by simp⟩
  left_inv x := Subtype.ext <| (directSquareAutomatonGroupIso M).injective <| by
    rw [MulEquiv.apply_symm_apply]
    exact Prod.ext ((mem_secondFactorSubgroup_iff M).mp x.2).symm rfl
  right_inv g := by simp
  map_mul' x y := by simp

/-- `secondFactorSubgroupIso M` sends generator `(q, true)` (`q_i^2`) to `M.toTreeAut q` (`q_i`).
-/
@[grind =] theorem secondFactorSubgroupIso_toTreeAut_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) :
    secondFactorSubgroupIso M
        ⟨⟨(directSquareAutomaton M).toTreeAut (q, true),
          (directSquareAutomaton M).toTreeAut_mem_automatonGroup (q, true)⟩,
          Subgroup.subset_closure ⟨q, rfl⟩⟩ =
      ⟨M.toTreeAut q, M.toTreeAut_mem_automatonGroup q⟩ := by
  change (directSquareAutomatonGroupIso M _).2 = _
  rw [directSquareAutomatonGroupIso_toTreeAut_true]

/-- Internal generation `⟨G₁, G₂⟩ = G_B`: `firstFactorSubgroup M ⊔ secondFactorSubgroup M = ⊤`. -/
@[simp, grind =] theorem firstFactorSubgroup_sup_secondFactorSubgroup
    (M : TreeAut.MealyAutomaton Q X) :
    firstFactorSubgroup M ⊔ secondFactorSubgroup M = ⊤ := by
  rw [eq_top_iff]; intro x _
  set p := directSquareAutomatonGroupIso M x
  have hx : x = (directSquareAutomatonGroupIso M).symm (p.1, 1) *
      (directSquareAutomatonGroupIso M).symm (1, p.2) := by
    rw [← map_mul, (by ext <;> simp : (p.1, (1 : M.automatonGroup)) * (1, p.2) = p),
      MulEquiv.symm_apply_apply]
  rw [hx]; exact Subgroup.mul_mem_sup (by simp) (by simp)

/-- Trivial intersection `G₁ ∩ G₂ = {e}`: `firstFactorSubgroup M ⊓ secondFactorSubgroup M = ⊥`. -/
@[simp, grind =] theorem firstFactorSubgroup_inf_secondFactorSubgroup
    (M : TreeAut.MealyAutomaton Q X) :
    firstFactorSubgroup M ⊓ secondFactorSubgroup M = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx₁, hx₂⟩
  rw [Subgroup.mem_bot]; apply (directSquareAutomatonGroupIso M).injective; rw [map_one]
  exact Prod.ext ((mem_secondFactorSubgroup_iff M).mp hx₂) ((mem_firstFactorSubgroup_iff M).mp hx₁)

/-- Active state set of `automatonABC` equals `{.a, .b, .c}`. -/
@[simp, grind =] theorem activeStateSet_automatonABC :
    activeStateSet automatonABC = {.a, .b, .c} := by ext q; simp

/-- Active state set of `automatonAB` equals `{.a, .b, .c}`. -/
@[simp, grind =] theorem activeStateSet_automatonAB :
    activeStateSet automatonAB = {.a, .b, .c} := by
  ext q; cases q <;>
    simp [← autAB_a_def, ← autAB_b_def, ← autAB_c_def, autAB_a_ne_one, autAB_b_ne_one,
      autAB_c_ne_one]

/-- Direct-square automaton specialization to `addingMachineAutomaton` over `Fin 2`:
`(directSquareAutomaton addingMachineAutomaton).automatonGroup ≃*
Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def addingMachineDirectSquareIso :
    (directSquareAutomaton addingMachineAutomaton).automatonGroup ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (directSquareAutomatonGroupIso addingMachineAutomaton).trans
    (addingMachineAutomatonGroupMulEquivInt.prodCongr addingMachineAutomatonGroupMulEquivInt)

/-- Direct-power automaton specialization to `addingMachineAutomaton` over `Fin 2`:
`(directPowerAutomaton addingMachineAutomaton L).automatonGroup ≃* (Fin L → Multiplicative ℤ)`. -/
noncomputable def addingMachineDirectPowerIso (L : ℕ) [NeZero L] :
    (directPowerAutomaton addingMachineAutomaton L).automatonGroup ≃*
      (Fin L → Multiplicative ℤ) :=
  (directPowerAutomatonGroupIso addingMachineAutomaton L).trans
    (MulEquiv.piCongrRight fun _ ↦ addingMachineAutomatonGroupMulEquivInt)

/-- Direct-square automaton realization of `GroupABC × GroupABC` over the unchanged 3-letter
alphabet `Fin 3`. -/
noncomputable def groupABCSquareIsoDirectSquareAutomatonGroup :
    GroupABC × GroupABC ≃* (directSquareAutomaton automatonABC).automatonGroup :=
  (groupABCIsoAutomatonGroup.prodCongr groupABCIsoAutomatonGroup).trans
    (directSquareAutomatonGroupIso automatonABC).symm

/-- `L`-fold direct-power automaton realization of `Fin L → GroupABC` over the unchanged 3-letter
alphabet `Fin 3`. -/
noncomputable def groupABCPowerIsoDirectPowerAutomatonGroup (L : ℕ) [NeZero L] :
    (Fin L → GroupABC) ≃* (directPowerAutomaton automatonABC L).automatonGroup :=
  (MulEquiv.piCongrRight fun _ ↦ groupABCIsoAutomatonGroup).trans
    (directPowerAutomatonGroupIso automatonABC L).symm

/-- Direct-square automaton realization of `GroupAB × GroupAB` over the unchanged 4-letter
alphabet `Fin 4`. -/
noncomputable def groupABSquareIsoDirectSquareAutomatonGroup :
    GroupAB × GroupAB ≃* (directSquareAutomaton automatonAB).automatonGroup :=
  (groupABIsoAutomatonGroup.prodCongr groupABIsoAutomatonGroup).trans
    (directSquareAutomatonGroupIso automatonAB).symm

/-- `L`-fold direct-power automaton realization of `Fin L → GroupAB` over the unchanged 4-letter
alphabet `Fin 4`. -/
noncomputable def groupABPowerIsoDirectPowerAutomatonGroup (L : ℕ) [NeZero L] :
    (Fin L → GroupAB) ≃* (directPowerAutomaton automatonAB L).automatonGroup :=
  (MulEquiv.piCongrRight fun _ ↦ groupABIsoAutomatonGroup).trans
    (directPowerAutomatonGroupIso automatonAB L).symm

end DirectSquare

/-! ### 4. Source-Errata Counterexamples to Unedited Transition Formulas -/

section ErrataCounterexamples

variable {Q X : Type*}

private theorem apply_of_wordPrefix_eq {w : ℕ → X} {u : List X} {n i : ℕ} {x : X}
    (hpref : TreeAut.wordPrefix w n = u) (hi : i < n) (hx : u[i]? = some x) : w i = x := by
  have h1 : (TreeAut.wordPrefix w n)[i]? = some (w i) := by
    rw [List.getElem?_eq_getElem (by simpa using hi), TreeAut.getElem_wordPrefix]
  rw [hpref] at h1
  exact Option.some.inj (h1.symm.trans hx)

/-- Literal encoding of the unedited direct-square transition formulas (`q_i^1` outputs
`M.output q` and steps to `(M.step q x, true)`, while `q_i^2` outputs `1` and steps to
`(M.step q x, false)` instead of holding state `q` stationary). -/
def rawPaperSquareAutomaton (M : TreeAut.MealyAutomaton Q X) :
    TreeAut.MealyAutomaton (Q × Bool) X where
  output p := if p.2 then 1 else M.output p.1
  step p x := (M.step p.1 x, !p.2)

/-- Definitional unfolding of `rawPaperSquareAutomaton M`. -/
theorem rawPaperSquareAutomaton_def (M : TreeAut.MealyAutomaton Q X) :
    rawPaperSquareAutomaton M =
      ⟨fun p ↦ if p.2 then 1 else M.output p.1, fun p x ↦ (M.step p.1 x, !p.2)⟩ := rfl

/-- Output permutation of `rawPaperSquareAutomaton M` at `(q, false)`. -/
@[simp, grind =] theorem output_rawPaperSquareAutomaton_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) : (rawPaperSquareAutomaton M).output (q, false) = M.output q := rfl

/-- Output permutation of `rawPaperSquareAutomaton M` at `(q, true)`. -/
@[simp, grind =] theorem output_rawPaperSquareAutomaton_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) : (rawPaperSquareAutomaton M).output (q, true) = 1 := rfl

/-- Transition of `rawPaperSquareAutomaton M` from `(q, false)` on `x`. -/
@[simp, grind =] theorem step_rawPaperSquareAutomaton_false (M : TreeAut.MealyAutomaton Q X)
    (q : Q) (x : X) : (rawPaperSquareAutomaton M).step (q, false) x = (M.step q x, true) := rfl

/-- Transition of `rawPaperSquareAutomaton M` from `(q, true)` on `x`. -/
@[simp, grind =] theorem step_rawPaperSquareAutomaton_true (M : TreeAut.MealyAutomaton Q X)
    (q : Q) (x : X) : (rawPaperSquareAutomaton M).step (q, true) x = (M.step q x, false) := rfl

/-- Counterexample to `q_i^2(a × b) = a × q_i(b)` for `rawPaperSquareAutomaton` on
`addingMachineAutomaton`: for `a = 0^\omega` and `b = 0^\omega`, `(true, true)` fixes index `1`
(`0`), whereas `a × q(b)` has `1` at index `1`. -/
theorem exists_rawPaperSquareAutomaton_addingMachine_true_smul_ne :
    ∃ a b : ℕ → Fin 2,
      (rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, true) •
          interleaveInfWord a b ≠
        interleaveInfWord a (addingMachineAutomaton.toTreeAut true • b) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have hinter : interleaveInfWord (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext n; simp [interleaveInfWord]
  have hlhs_pref : TreeAut.wordPrefix
      ((rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, true) •
        interleaveInfWord (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 0)) 2 = [0, 0] := by
    rw [hinter, TreeAut.wordPrefix_smul, TreeAut.wordPrefix_const]; simp [List.replicate]
  have hlhs1 := apply_of_wordPrefix_eq hlhs_pref (i := 1) (x := 0) (by omega) rfl
  have hrhs1 : interleaveInfWord (fun _ ↦ (0 : Fin 2))
      (addingMachineAutomaton.toTreeAut true • fun _ ↦ 0) 1 = 1 := by
    change interleaveInfWord (fun _ ↦ (0 : Fin 2))
      (addingMachineAutomaton.toTreeAut true • fun _ ↦ 0) (2 * 0 + 1) = 1
    rw [interleaveInfWord_two_mul_add_one, TreeAut.smul_infWord_apply, TreeAut.wordPrefix_zero,
      TreeAut.restrict_nil, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut,
      output_addingMachineAutomaton_true]
    decide
  have h1 := congrFun h 1; rw [hlhs1, hrhs1] at h1; exact absurd h1 (by decide)

/-- Counterexample to `q_i^1(a × b) = q_i(a) × b` for `rawPaperSquareAutomaton` on
`addingMachineAutomaton`: for `a = 1 0^\omega` and `b = 0^\omega`, `(true, false)` sends
`[1, 0, 0]` to `[0, 0, 0]` (fixing index `2`), whereas `q(a) × b` has `1` at index `2` because the
carry propagates in `a`. -/
theorem exists_rawPaperSquareAutomaton_addingMachine_false_smul_ne :
    ∃ a b : ℕ → Fin 2,
      (rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, false) •
          interleaveInfWord a b ≠
        interleaveInfWord (addingMachineAutomaton.toTreeAut true • a) b := by
  let a : ℕ → Fin 2 := TreeAut.prependWord [1] (fun _ ↦ 0)
  let b : ℕ → Fin 2 := fun _ ↦ 0
  refine ⟨a, b, fun h ↦ ?_⟩
  have hab_pref : TreeAut.wordPrefix (interleaveInfWord a b) 3 = [1, 0, 0] := by
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ,
      TreeAut.wordPrefix_zero]
    simp [show interleaveInfWord a b 0 = 1 by simpa [a] using interleaveInfWord_two_mul a b 0,
      show interleaveInfWord a b 1 = 0 by simpa [b] using interleaveInfWord_two_mul_add_one a b 0,
      show interleaveInfWord a b 2 = 0 by simpa [a] using interleaveInfWord_two_mul a b 1]
  have hlhs_pref : TreeAut.wordPrefix
      ((rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, false) •
        interleaveInfWord a b) 3 = [0, 0, 0] := by rw [TreeAut.wordPrefix_smul, hab_pref]; simp
  have ha_pref : TreeAut.wordPrefix a 2 = [1, 0] := by
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero]; simp [a]
  have hqa_pref : TreeAut.wordPrefix (addingMachineAutomaton.toTreeAut true • a) 2 = [0, 1] := by
    rw [TreeAut.wordPrefix_smul, ha_pref]; simp
  have hlhs2 := apply_of_wordPrefix_eq hlhs_pref (i := 2) (x := 0) (by omega) rfl
  have hrhs2 : interleaveInfWord (addingMachineAutomaton.toTreeAut true • a) b 2 = 1 := by
    change interleaveInfWord (addingMachineAutomaton.toTreeAut true • a) b (2 * 1) = 1
    rw [interleaveInfWord_two_mul, apply_of_wordPrefix_eq hqa_pref (i := 1) (x := 1) (by omega) rfl]
  have h2 := congrFun h 2; rw [hlhs2, hrhs2] at h2; exact absurd h2 (by decide)

/-- Cross-state commutativity fails for `rawPaperSquareAutomaton addingMachineAutomaton`:
`(true, false)` and `(true, true)` map `[0, 1]` to `[1, 1]` vs `[1, 0]` in opposite orders. -/
theorem not_commute_rawPaperSquareAutomaton_addingMachine :
    ¬ Commute ((rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, false))
        ((rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, true)) := fun h ↦ by
  have hw := congrArg (fun g : TreeAut (Fin 2) ↦ g [0, 1]) h.eq; simp at hw

private theorem mul_comm_automatonGroup_addingMachine
    (x y : addingMachineAutomaton.automatonGroup) : x * y = y * x :=
  addingMachineAutomatonGroupMulEquivInt.injective (by rw [map_mul, map_mul, mul_comm])

/-- The unedited direct-square automaton on `addingMachineAutomaton` does NOT define a group
isomorphic to `addingMachineAutomaton.automatonGroup × addingMachineAutomaton.automatonGroup`
(`ℤ × ℤ`), because the generated group is non-abelian whereas `ℤ × ℤ` is abelian. -/
theorem isEmpty_rawPaperSquareAutomaton_addingMachine_mulEquiv :
    IsEmpty ((rawPaperSquareAutomaton addingMachineAutomaton).automatonGroup ≃*
      addingMachineAutomaton.automatonGroup × addingMachineAutomaton.automatonGroup) := by
  refine ⟨fun e ↦ not_commute_rawPaperSquareAutomaton_addingMachine ?_⟩
  let u₁ : (rawPaperSquareAutomaton addingMachineAutomaton).automatonGroup :=
    ⟨(rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, false),
      (rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut_mem_automatonGroup (true, false)⟩
  let u₂ : (rawPaperSquareAutomaton addingMachineAutomaton).automatonGroup :=
    ⟨(rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut (true, true),
      (rawPaperSquareAutomaton addingMachineAutomaton).toTreeAut_mem_automatonGroup (true, true)⟩
  have hprod : e u₁ * e u₂ = e u₂ * e u₁ :=
    Prod.ext (mul_comm_automatonGroup_addingMachine (e u₁).1 (e u₂).1)
      (mul_comm_automatonGroup_addingMachine (e u₁).2 (e u₂).2)
  have hu : u₁ * u₂ = u₂ * u₁ := e.injective (by rw [map_mul, map_mul, hprod])
  exact congrArg Subtype.val hu

/-- Cross-state commutativity also fails for `rawPaperSquareAutomaton automatonABC` over `Fin 3`:
`(.b, false)` and `(.c, true)` do not commute on `[2, 0, 0]`. -/
theorem not_commute_rawPaperSquareAutomaton_automatonABC :
    ¬ Commute ((rawPaperSquareAutomaton automatonABC).toTreeAut (.b, false))
        ((rawPaperSquareAutomaton automatonABC).toTreeAut (.c, true)) := fun h ↦ by
  have hw := congrArg (fun g : TreeAut (Fin 3) ↦ g [2, 0, 0]) h.eq; simp at hw

/-- Literal encoding of the unedited `L`-fold direct-power transition formulas: `j = 0` (`q_i^1`)
outputs `M.output q` and steps to `(M.step q x, (0 + 1) mod L)`, while `j ≠ 0` outputs `1` and
steps to `(M.step q x, (j + 1) mod L)`. -/
def rawPaperPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] :
    TreeAut.MealyAutomaton (Q × Fin L) X where
  output p := if p.2.1 = 0 then M.output p.1 else 1
  step p x := (M.step p.1 x, ⟨(p.2.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

/-- Definitional unfolding of `rawPaperPowerAutomaton M L`. -/
theorem rawPaperPowerAutomaton_def (M : TreeAut.MealyAutomaton Q X) (L : ℕ) [NeZero L] :
    rawPaperPowerAutomaton M L =
      ⟨fun p ↦ if p.2.1 = 0 then M.output p.1 else 1,
        fun p x ↦ (M.step p.1 x, ⟨(p.2.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)⟩ := rfl

/-- Output permutation of `rawPaperPowerAutomaton M L` at `(q, j)`. -/
@[simp, grind =] theorem output_rawPaperPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) :
    (rawPaperPowerAutomaton M L).output (q, j) = if j.1 = 0 then M.output q else 1 := rfl

/-- Transition of `rawPaperPowerAutomaton M L` at `(q, j)` and `x`. -/
@[simp, grind =] theorem step_rawPaperPowerAutomaton (M : TreeAut.MealyAutomaton Q X) (L : ℕ)
    [NeZero L] (q : Q) (j : Fin L) (x : X) :
    (rawPaperPowerAutomaton M L).step (q, j) x =
      (M.step q x, ⟨(j.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := rfl

/-- Counterexample to position-modulo-`L` invariance for `rawPaperPowerAutomaton` at `L = 3` on
`addingMachineAutomaton`: state `(true, 1)` (1-based `q^2`) modifies coordinate `n = 2` (1-based
position `3`) of `110^\omega`, violating congruence modulo `3` under both 0-based (`2 % 3 ≠ 1`)
and 1-based (`(2 + 1) % 3 ≠ (1 + 1) % 3`) indexing. -/
theorem exists_rawPaperPowerAutomaton_addingMachine_three_mod_ne :
    ∃ (j : Fin 3) (w : ℕ → Fin 2) (n : ℕ),
      n % 3 ≠ j.1 ∧ (n + 1) % 3 ≠ (j.1 + 1) % 3 ∧
        ((rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, j) • w) n ≠ w n := by
  let w : ℕ → Fin 2 := TreeAut.prependWord [1, 1, 0] (fun _ ↦ 0)
  refine ⟨1, w, 2, by decide, by decide, ?_⟩
  have hw_pref : TreeAut.wordPrefix w 3 = [1, 1, 0] := by
    simpa [w] using TreeAut.wordPrefix_prependWord_self ([1, 1, 0] : List (Fin 2)) (fun _ ↦ 0)
  have hsmul_pref :
      TreeAut.wordPrefix
          ((rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, 1) • w) 3 =
        [1, 1, 1] := by
    rw [TreeAut.wordPrefix_smul, hw_pref]; simp
  rw [apply_of_wordPrefix_eq hsmul_pref (i := 2) (x := 1) (by omega) rfl,
    show w 2 = 0 by simp [w]]
  decide

/-- States `(true, 0)` and `(true, 1)` of `rawPaperPowerAutomaton addingMachineAutomaton 3` do not
commute (evaluated on `[0, 1, 0]`). -/
theorem not_commute_rawPaperPowerAutomaton_addingMachine_three :
    ¬ Commute ((rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, 0))
        ((rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, 1)) := fun h ↦ by
  have hw := congrArg (fun g : TreeAut (Fin 2) ↦ g [0, 1, 0]) h.eq; simp at hw

/-- At `L = 3`, `rawPaperPowerAutomaton addingMachineAutomaton 3` does NOT define a group
isomorphic to `Fin 3 → addingMachineAutomaton.automatonGroup` (`ℤ³`). -/
theorem isEmpty_rawPaperPowerAutomaton_addingMachine_three_mulEquiv :
    IsEmpty ((rawPaperPowerAutomaton addingMachineAutomaton 3).automatonGroup ≃*
      (Fin 3 → addingMachineAutomaton.automatonGroup)) := by
  refine ⟨fun e ↦ not_commute_rawPaperPowerAutomaton_addingMachine_three ?_⟩
  let u₀ : (rawPaperPowerAutomaton addingMachineAutomaton 3).automatonGroup :=
    ⟨(rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, 0),
      (rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut_mem_automatonGroup (true, 0)⟩
  let u₁ : (rawPaperPowerAutomaton addingMachineAutomaton 3).automatonGroup :=
    ⟨(rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut (true, 1),
      (rawPaperPowerAutomaton addingMachineAutomaton 3).toTreeAut_mem_automatonGroup (true, 1)⟩
  have hpi : e u₀ * e u₁ = e u₁ * e u₀ :=
    funext fun j ↦ mul_comm_automatonGroup_addingMachine (e u₀ j) (e u₁ j)
  have hu : u₀ * u₁ = u₁ * u₀ := e.injective (by rw [map_mul, map_mul, hpi])
  exact congrArg Subtype.val hu

end ErrataCounterexamples

end Papers.arxiv_1811_02115
