module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoriia Korchemna, "Examples of defining
   groups by finite automata", arXiv:1811.02115v1, https://arxiv.org/abs/1811.02115v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic
public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Three-Active-State Automaton Realization of $G_{ABC}$

This module formalizes the finite-automaton realization of the Coxeter-like presented group
$$G_{ABC} = \langle A, B, C \mid A^2, B^2, C^2, (ABC)^2 \rangle$$
over the three-letter alphabet `Fin 3` under standard Lean axioms:

1. **Presentation and algebraic normal form of $G_{ABC}$**:
   The generator alphabet `GenABC`, defining relator set `relsABC`, presented group `GroupABC`,
   canonical involution generators `genABC_A`, `genABC_B`, `genABC_C`, universal lift
   `liftGroupABC`, commutativity of $X = AB$ and $Y = AC$ (`commute_genABC_AB_AC`), the normal
   form $X^z Y^w A^\varepsilon$ (`exists_normalForm_groupABC`), and exhaustion of all non-identity
   elements of `GroupABC` by eight reduced path word families (`eq_pathWord_of_ne_one_groupABC`).
2. **Three-active-state Mealy automaton `automatonABC` over `Fin 3`**:
   The four-state set `StateABC` (trivial state `.e` and three active states `.a`, `.b`, `.c`),
   the invertible Mealy automaton `automatonABC`, state automorphisms `autABC_a`, `autABC_b`,
   `autABC_c`, injectivity of `automatonABC.toTreeAut`, active-state cardinality `3`, closure
   description of `automatonABC.automatonGroup`, and satisfaction of the defining relations
   $a^2 = b^2 = c^2 = (abc)^2 = 1$ in `TreeAut (Fin 3)`.
3. **Non-triviality of reduced path words and group isomorphism**:
   Infinite order of $ab$, $ba$, $ac$, $ca$, $bc$, $cb$, non-triviality of all eight reduced path
   word families in `TreeAut (Fin 3)`, the canonical group isomorphism
   `groupABCIsoAutomatonGroup : GroupABC ≃* automatonABC.automatonGroup`, infinitude of both
   groups, and the structural summary `exists_three_active_state_automaton_groupABC`.

## Main declarations

- `Papers.arxiv_1811_02115.GenABC`, `Papers.arxiv_1811_02115.relsABC`,
  `Papers.arxiv_1811_02115.GroupABC`, `Papers.arxiv_1811_02115.genABC_A`,
  `Papers.arxiv_1811_02115.genABC_B`, `Papers.arxiv_1811_02115.genABC_C`,
  `Papers.arxiv_1811_02115.liftGroupABC`
- `Papers.arxiv_1811_02115.commute_genABC_AB_AC`,
  `Papers.arxiv_1811_02115.exists_normalForm_groupABC`,
  `Papers.arxiv_1811_02115.eq_pathWord_of_ne_one_groupABC`
- `Papers.arxiv_1811_02115.StateABC`, `Papers.arxiv_1811_02115.automatonABC`,
  `Papers.arxiv_1811_02115.autABC_a`, `Papers.arxiv_1811_02115.autABC_b`,
  `Papers.arxiv_1811_02115.autABC_c`,
  `Papers.arxiv_1811_02115.injective_toTreeAut_automatonABC`,
  `Papers.arxiv_1811_02115.activeStates_automatonABC`,
  `Papers.arxiv_1811_02115.natCard_activeStates_automatonABC`,
  `Papers.arxiv_1811_02115.automatonGroup_automatonABC_eq_closure`
- `Papers.arxiv_1811_02115.autABC_a_sq`, `Papers.arxiv_1811_02115.autABC_b_sq`,
  `Papers.arxiv_1811_02115.autABC_c_sq`, `Papers.arxiv_1811_02115.autABC_abc_sq`,
  `Papers.arxiv_1811_02115.autABC_cba_sq`,
  `Papers.arxiv_1811_02115.autABC_ac_pow_ne_one`,
  `Papers.arxiv_1811_02115.autABC_ab_pow_ne_one`,
  `Papers.arxiv_1811_02115.autABC_bc_pow_ne_one`
- `Papers.arxiv_1811_02115.groupABCToTreeAut`,
  `Papers.arxiv_1811_02115.injective_groupABCToTreeAut`,
  `Papers.arxiv_1811_02115.groupABCIsoAutomatonGroup`,
  `Papers.arxiv_1811_02115.instInfiniteAutomatonGroupABC`,
  `Papers.arxiv_1811_02115.instInfiniteGroupABC`,
  `Papers.arxiv_1811_02115.exists_three_active_state_automaton_groupABC`

## Source correspondence

- `DefGroupsByAutomata.tex` (`arXiv:1811.02115v1`), Section 2 (lines 93–163):
  - Presentation of $G_{ABC}$ (line 93): `GenABC`, `relsABC`, `GroupABC`, `genABC_A`, `genABC_B`,
    `genABC_C`, `genABC_A_sq`, `genABC_B_sq`, `genABC_C_sq`, `genABC_ABC_sq`.
  - Wreath recursion (1)–(3) and Moore diagram (lines 106–113): `StateABC`, `automatonABC`,
    `autABC_a`, `autABC_b`, `autABC_c`, `activeStates_automatonABC`,
    `natCard_activeStates_automatonABC`.
  - Verification of defining relations in `<a, b, c>` (lines 115–123): `autABC_c_sq`,
    `autABC_a_sq`, `autABC_b_sq`, `autABC_abc_sq`, `autABC_cba_sq`.
  - Cayley-graph path reduction to word types `[1]`–`[8]` (lines 124–142):
    `commute_genABC_AB_AC`, `exists_normalForm_groupABC`, `eq_pathWord_of_ne_one_groupABC`.
  - Non-triviality of powers and word types `[1]`–`[8]` (lines 144–162):
    `autABC_ac_pow_ne_one`, `autABC_ca_pow_ne_one`, `autABC_ab_pow_ne_one`,
    `autABC_ba_pow_ne_one`, `autABC_bc_pow_ne_one`, `autABC_cb_pow_ne_one`,
    `autABC_pathWord_one_ne_one` through `autABC_pathWord_eight_ne_one`.
  - Theorem 1 (lines 101–103): `groupABCIsoAutomatonGroup`,
    `exists_three_active_state_automaton_groupABC`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_02115

/-! ### 1. Presentation and Algebraic Normal Form of $G_{ABC}$ -/

/-- Three-element generator alphabet $\{A, B, C\}$ for the presented group $G_{ABC}$. -/
inductive GenABC : Type
  /-- First generator symbol $A$. -/
  | A : GenABC
  /-- Second generator symbol $B$. -/
  | B : GenABC
  /-- Third generator symbol $C$. -/
  | C : GenABC
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `GenABC` enumerating `GenABC.A`, `GenABC.B`, and `GenABC.C`. -/
instance instFintypeGenABC : Fintype GenABC where
  elems := ⟨[GenABC.A, GenABC.B, GenABC.C], by decide⟩
  complete := by rintro (_ | _ | _) <;> simp

@[simp, grind =]
theorem card_genABC : Fintype.card GenABC = 3 := by decide

/-- Cardinality of the generator alphabet `GenABC` as a `Nat.card`. -/
@[grind =]
theorem natCard_genABC : Nat.card GenABC = 3 := by
  rw [Nat.card_eq_fintype_card, card_genABC]

/-- Defining relator set $\{A^2, B^2, C^2, (ABC)^2\} \subseteq F(A, B, C)$ for $G_{ABC}$. -/
def relsABC : Set (FreeGroup GenABC) :=
  {(FreeGroup.of .A) ^ 2, (FreeGroup.of .B) ^ 2, (FreeGroup.of .C) ^ 2,
    (FreeGroup.of .A * FreeGroup.of .B * FreeGroup.of .C) ^ 2}

theorem relsABC_def :
    relsABC = {(FreeGroup.of .A) ^ 2, (FreeGroup.of .B) ^ 2, (FreeGroup.of .C) ^ 2,
      (FreeGroup.of .A * FreeGroup.of .B * FreeGroup.of .C) ^ 2} := rfl

@[simp, grind =]
theorem mem_relsABC_iff {w : FreeGroup GenABC} :
    w ∈ relsABC ↔
      w = (FreeGroup.of .A) ^ 2 ∨ w = (FreeGroup.of .B) ^ 2 ∨ w = (FreeGroup.of .C) ^ 2 ∨
        w = (FreeGroup.of .A * FreeGroup.of .B * FreeGroup.of .C) ^ 2 := by
  simp [relsABC]

/-- Presented group $G_{ABC} = \langle A, B, C \mid A^2, B^2, C^2, (ABC)^2 \rangle$. -/
abbrev GroupABC : Type := PresentedGroup relsABC

/-- First canonical generator $A \in G_{ABC}$. -/
def genABC_A : GroupABC := PresentedGroup.of .A

/-- Second canonical generator $B \in G_{ABC}$. -/
def genABC_B : GroupABC := PresentedGroup.of .B

/-- Third canonical generator $C \in G_{ABC}$. -/
def genABC_C : GroupABC := PresentedGroup.of .C

theorem genABC_A_def : genABC_A = PresentedGroup.of .A := rfl

theorem genABC_B_def : genABC_B = PresentedGroup.of .B := rfl

theorem genABC_C_def : genABC_C = PresentedGroup.of .C := rfl

private theorem mul_self_of_sq_eq_one {G : Type*} [Group G] {g : G} (h : g ^ 2 = 1) :
    g * g = 1 := by
  rwa [sq] at h

private theorem inv_eq_self_of_sq_eq_one {G : Type*} [Group G] {g : G} (h : g ^ 2 = 1) :
    g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (mul_self_of_sq_eq_one h)

/-- Defining relation $A^2 = 1$ in $G_{ABC}$. -/
@[simp, grind =]
theorem genABC_A_sq : genABC_A ^ 2 = 1 := by
  change (PresentedGroup.mk relsABC (FreeGroup.of .A)) ^ 2 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp)

/-- Defining relation $B^2 = 1$ in $G_{ABC}$. -/
@[simp, grind =]
theorem genABC_B_sq : genABC_B ^ 2 = 1 := by
  change (PresentedGroup.mk relsABC (FreeGroup.of .B)) ^ 2 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp)

/-- Defining relation $C^2 = 1$ in $G_{ABC}$. -/
@[simp, grind =]
theorem genABC_C_sq : genABC_C ^ 2 = 1 := by
  change (PresentedGroup.mk relsABC (FreeGroup.of .C)) ^ 2 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp)

/-- Defining relation $(ABC)^2 = 1$ in $G_{ABC}$. -/
@[simp, grind =]
theorem genABC_ABC_sq : (genABC_A * genABC_B * genABC_C) ^ 2 = 1 := by
  change (PresentedGroup.mk relsABC (FreeGroup.of .A) *
    PresentedGroup.mk relsABC (FreeGroup.of .B) *
    PresentedGroup.mk relsABC (FreeGroup.of .C)) ^ 2 = 1
  rw [← map_mul, ← map_mul, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp)

@[simp, grind =]
theorem genABC_A_mul_self : genABC_A * genABC_A = 1 := mul_self_of_sq_eq_one genABC_A_sq

@[simp, grind =]
theorem genABC_B_mul_self : genABC_B * genABC_B = 1 := mul_self_of_sq_eq_one genABC_B_sq

@[simp, grind =]
theorem genABC_C_mul_self : genABC_C * genABC_C = 1 := mul_self_of_sq_eq_one genABC_C_sq

@[simp, grind =]
theorem genABC_A_inv : genABC_A⁻¹ = genABC_A := inv_eq_self_of_sq_eq_one genABC_A_sq

@[simp, grind =]
theorem genABC_B_inv : genABC_B⁻¹ = genABC_B := inv_eq_self_of_sq_eq_one genABC_B_sq

@[simp, grind =]
theorem genABC_C_inv : genABC_C⁻¹ = genABC_C := inv_eq_self_of_sq_eq_one genABC_C_sq

/-- Generator assignment `GenABC → G` sending `.A ↦ a`, `.B ↦ b`, and `.C ↦ c`. -/
def genABCFun {G : Type*} (a b c : G) : GenABC → G
  | .A => a
  | .B => b
  | .C => c

@[simp, grind =]
theorem genABCFun_A {G : Type*} (a b c : G) : genABCFun a b c .A = a := rfl

@[simp, grind =]
theorem genABCFun_B {G : Type*} (a b c : G) : genABCFun a b c .B = b := rfl

@[simp, grind =]
theorem genABCFun_C {G : Type*} (a b c : G) : genABCFun a b c .C = c := rfl

/-- Universal group homomorphism $G_{ABC} \to G$ sending $A, B, C$ to elements $a, b, c \in G$
satisfying $a^2 = b^2 = c^2 = (abc)^2 = 1$. -/
def liftGroupABC {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (habc : (a * b * c) ^ 2 = 1) :
    GroupABC →* G :=
  PresentedGroup.toGroup (f := genABCFun a b c) (by
    rintro r hr
    rcases mem_relsABC_iff.mp hr with rfl | rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using habc)

@[simp, grind =]
theorem liftGroupABC_genABC_A {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (habc : (a * b * c) ^ 2 = 1) :
    liftGroupABC a b c ha hb hc habc genABC_A = a := by
  change PresentedGroup.toGroup _ (PresentedGroup.of GenABC.A) = a
  rw [PresentedGroup.toGroup.of, genABCFun_A]

@[simp, grind =]
theorem liftGroupABC_genABC_B {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (habc : (a * b * c) ^ 2 = 1) :
    liftGroupABC a b c ha hb hc habc genABC_B = b := by
  change PresentedGroup.toGroup _ (PresentedGroup.of GenABC.B) = b
  rw [PresentedGroup.toGroup.of, genABCFun_B]

@[simp, grind =]
theorem liftGroupABC_genABC_C {G : Type*} [Group G] (a b c : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (habc : (a * b * c) ^ 2 = 1) :
    liftGroupABC a b c ha hb hc habc genABC_C = c := by
  change PresentedGroup.toGroup _ (PresentedGroup.of GenABC.C) = c
  rw [PresentedGroup.toGroup.of, genABCFun_C]

/-- Two homomorphisms out of `GroupABC` are equal iff they agree on `genABC_A`, `genABC_B`, and
`genABC_C`. -/
theorem hom_ext_groupABC {G : Type*} [Group G] {φ ψ : GroupABC →* G}
    (hA : φ genABC_A = ψ genABC_A) (hB : φ genABC_B = ψ genABC_B)
    (hC : φ genABC_C = ψ genABC_C) : φ = ψ :=
  PresentedGroup.ext fun
    | .A => hA
    | .B => hB
    | .C => hC

/-- Conjugating $AB$ by the involution $A$ in $G_{ABC}$ inverts $AB$:
$A(AB)A = BA = (AB)^{-1}$. -/
theorem genABC_A_conj_AB :
    genABC_A * (genABC_A * genABC_B) * genABC_A = (genABC_A * genABC_B)⁻¹ := by
  rw [mul_inv_rev, genABC_A_inv, genABC_B_inv, ← mul_assoc, genABC_A_mul_self, one_mul]

/-- Conjugating $AC$ by the involution $A$ in $G_{ABC}$ inverts $AC$:
$A(AC)A = CA = (AC)^{-1}$. -/
theorem genABC_A_conj_AC :
    genABC_A * (genABC_A * genABC_C) * genABC_A = (genABC_A * genABC_C)⁻¹ := by
  rw [mul_inv_rev, genABC_A_inv, genABC_C_inv, ← mul_assoc, genABC_A_mul_self, one_mul]

/-- In $G_{ABC}$, the elements $AB$ and $AC$ commute: $(AB)(AC) = (AC)(AB)$. -/
theorem commute_genABC_AB_AC :
    Commute (genABC_A * genABC_B) (genABC_A * genABC_C) := by
  have hcab : genABC_C * genABC_A * genABC_B = genABC_B * genABC_A * genABC_C := by
    have hsq := mul_self_of_sq_eq_one genABC_ABC_sq
    calc genABC_C * genABC_A * genABC_B
        = (genABC_B * (genABC_A * genABC_A) * genABC_B) *
            (genABC_C * genABC_A * genABC_B) * (genABC_C * genABC_C) := by simp
      _ = genABC_B * genABC_A *
            ((genABC_A * genABC_B * genABC_C) * (genABC_A * genABC_B * genABC_C)) *
            genABC_C := by simp only [mul_assoc]
      _ = genABC_B * genABC_A * genABC_C := by rw [hsq, mul_one]
  change (genABC_A * genABC_B) * (genABC_A * genABC_C) =
    (genABC_A * genABC_C) * (genABC_A * genABC_B)
  calc (genABC_A * genABC_B) * (genABC_A * genABC_C)
      = genABC_A * (genABC_B * genABC_A * genABC_C) := by simp only [mul_assoc]
    _ = genABC_A * (genABC_C * genABC_A * genABC_B) := by rw [hcab]
    _ = (genABC_A * genABC_C) * (genABC_A * genABC_B) := by simp only [mul_assoc]

private theorem genABC_A_mul_zpow_AB (z : ℤ) :
    genABC_A * (genABC_A * genABC_B) ^ z = (genABC_A * genABC_B) ^ (-z) * genABC_A := by
  have hconj :
      genABC_A * (genABC_A * genABC_B) ^ z * genABC_A = (genABC_A * genABC_B) ^ (-z) := by
    calc genABC_A * (genABC_A * genABC_B) ^ z * genABC_A
        = MulAut.conj genABC_A ((genABC_A * genABC_B) ^ z) := by
            simp [MulAut.conj_apply]
      _ = (MulAut.conj genABC_A (genABC_A * genABC_B)) ^ z := map_zpow _ _ z
      _ = ((genABC_A * genABC_B)⁻¹) ^ z := by
            simp [MulAut.conj_apply, genABC_A_conj_AB]
      _ = (genABC_A * genABC_B) ^ (-z) := by rw [inv_zpow, zpow_neg]
  calc genABC_A * (genABC_A * genABC_B) ^ z
      = (genABC_A * (genABC_A * genABC_B) ^ z * genABC_A) * genABC_A := by
          simp [mul_assoc]
    _ = (genABC_A * genABC_B) ^ (-z) * genABC_A := by rw [hconj]

private theorem genABC_A_mul_zpow_AC (w : ℤ) :
    genABC_A * (genABC_A * genABC_C) ^ w = (genABC_A * genABC_C) ^ (-w) * genABC_A := by
  have hconj :
      genABC_A * (genABC_A * genABC_C) ^ w * genABC_A = (genABC_A * genABC_C) ^ (-w) := by
    calc genABC_A * (genABC_A * genABC_C) ^ w * genABC_A
        = MulAut.conj genABC_A ((genABC_A * genABC_C) ^ w) := by
            simp [MulAut.conj_apply]
      _ = (MulAut.conj genABC_A (genABC_A * genABC_C)) ^ w := map_zpow _ _ w
      _ = ((genABC_A * genABC_C)⁻¹) ^ w := by
            simp [MulAut.conj_apply, genABC_A_conj_AC]
      _ = (genABC_A * genABC_C) ^ (-w) := by rw [inv_zpow, zpow_neg]
  calc genABC_A * (genABC_A * genABC_C) ^ w
      = (genABC_A * (genABC_A * genABC_C) ^ w * genABC_A) * genABC_A := by
          simp [mul_assoc]
    _ = (genABC_A * genABC_C) ^ (-w) * genABC_A := by rw [hconj]

private theorem genABC_A_mul_cond (ε : Bool) :
    genABC_A * (if ε then genABC_A else 1) = if !ε then genABC_A else 1 := by
  cases ε <;> simp

/-- Every element $g \in G_{ABC}$ admits a normal form $(AB)^z (AC)^w A^\varepsilon$ for some
$z, w \in \mathbb{Z}$ and $\varepsilon \in \mathrm{Bool}$. -/
theorem exists_normalForm_groupABC (g : GroupABC) :
    ∃ (z w : ℤ) (ε : Bool),
      g = (genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ w *
        (if ε then genABC_A else 1) := by
  let S : Set GroupABC :=
    {x | ∃ (z w : ℤ) (ε : Bool),
      x = (genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ w *
        (if ε then genABC_A else 1)}
  have hone : (1 : GroupABC) ∈ S := ⟨0, 0, false, by simp⟩
  have hmulA : ∀ x ∈ S, genABC_A * x ∈ S := by
    rintro _ ⟨z, w, ε, rfl⟩
    refine ⟨-z, -w, !ε, ?_⟩
    calc genABC_A * ((genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ w *
          (if ε then genABC_A else 1))
        = (genABC_A * (genABC_A * genABC_B) ^ z) * (genABC_A * genABC_C) ^ w *
            (if ε then genABC_A else 1) := by simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ (-z) * (genABC_A * (genABC_A * genABC_C) ^ w) *
            (if ε then genABC_A else 1) := by
              rw [genABC_A_mul_zpow_AB]; simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ (-z) * (genABC_A * genABC_C) ^ (-w) *
            (genABC_A * (if ε then genABC_A else 1)) := by
              rw [genABC_A_mul_zpow_AC]; simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ (-z) * (genABC_A * genABC_C) ^ (-w) *
            (if !ε then genABC_A else 1) := by rw [genABC_A_mul_cond]
  have hmulB : ∀ x ∈ S, genABC_B * x ∈ S := by
    intro x hx
    obtain ⟨z, w, ε, hAx⟩ := hmulA x hx
    refine ⟨-1 + z, w, ε, ?_⟩
    have hBx : genABC_B * x = (genABC_A * genABC_B)⁻¹ * (genABC_A * x) := by
      rw [mul_inv_rev, genABC_A_inv, genABC_B_inv, mul_assoc, ← mul_assoc genABC_A genABC_A x,
        genABC_A_mul_self, one_mul]
    calc genABC_B * x
        = (genABC_A * genABC_B)⁻¹ * (genABC_A * x) := hBx
      _ = (genABC_A * genABC_B) ^ (-1 : ℤ) *
            ((genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ w *
              (if ε then genABC_A else 1)) := by rw [hAx, zpow_neg_one]
      _ = ((genABC_A * genABC_B) ^ (-1 : ℤ) * (genABC_A * genABC_B) ^ z) *
            (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) := by simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ (-1 + z) * (genABC_A * genABC_C) ^ w *
            (if ε then genABC_A else 1) := by rw [← zpow_add]
  have hmulC : ∀ x ∈ S, genABC_C * x ∈ S := by
    intro x hx
    obtain ⟨z, w, ε, hAx⟩ := hmulA x hx
    refine ⟨z, -1 + w, ε, ?_⟩
    have hCx : genABC_C * x = (genABC_A * genABC_C)⁻¹ * (genABC_A * x) := by
      rw [mul_inv_rev, genABC_A_inv, genABC_C_inv, mul_assoc, ← mul_assoc genABC_A genABC_A x,
        genABC_A_mul_self, one_mul]
    have hcomm : Commute ((genABC_A * genABC_C) ^ (-1 : ℤ)) ((genABC_A * genABC_B) ^ z) :=
      commute_genABC_AB_AC.symm.zpow_zpow (-1) z
    calc genABC_C * x
        = (genABC_A * genABC_C)⁻¹ * (genABC_A * x) := hCx
      _ = (genABC_A * genABC_C) ^ (-1 : ℤ) *
            ((genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ w *
              (if ε then genABC_A else 1)) := by rw [hAx, zpow_neg_one]
      _ = ((genABC_A * genABC_C) ^ (-1 : ℤ) * (genABC_A * genABC_B) ^ z) *
            (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) := by simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ z *
            ((genABC_A * genABC_C) ^ (-1 : ℤ) * (genABC_A * genABC_C) ^ w) *
            (if ε then genABC_A else 1) := by rw [hcomm.eq]; simp only [mul_assoc]
      _ = (genABC_A * genABC_B) ^ z * (genABC_A * genABC_C) ^ (-1 + w) *
            (if ε then genABC_A else 1) := by rw [← zpow_add]
  let H : Subgroup GroupABC :=
    { carrier := {u | ∀ x ∈ S, u * x ∈ S ∧ u⁻¹ * x ∈ S}
      one_mem' := fun x hx ↦ ⟨by rwa [one_mul], by rwa [inv_one, one_mul]⟩
      mul_mem' := fun {u₁ u₂} hu₁ hu₂ x hx ↦
        ⟨by rw [mul_assoc]; exact (hu₁ _ (hu₂ x hx).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hu₂ _ (hu₁ x hx).2).2⟩
      inv_mem' := fun {u} hu x hx ↦ ⟨(hu x hx).2, by rw [inv_inv]; exact (hu x hx).1⟩ }
  have hgH : g ∈ H := PresentedGroup.generated_by relsABC H (fun
    | .A => fun x hx ↦ by
        change genABC_A * x ∈ S ∧ genABC_A⁻¹ * x ∈ S
        rw [genABC_A_inv]
        exact ⟨hmulA x hx, hmulA x hx⟩
    | .B => fun x hx ↦ by
        change genABC_B * x ∈ S ∧ genABC_B⁻¹ * x ∈ S
        rw [genABC_B_inv]
        exact ⟨hmulB x hx, hmulB x hx⟩
    | .C => fun x hx ↦ by
        change genABC_C * x ∈ S ∧ genABC_C⁻¹ * x ∈ S
        rw [genABC_C_inv]
        exact ⟨hmulC x hx, hmulC x hx⟩) g
  have hg1 : g * 1 ∈ S := (hgH 1 hone).1
  rwa [mul_one] at hg1

private theorem pow_BA_succ (k : ℕ) :
    (genABC_B * genABC_A) ^ (k + 1) = genABC_B * (genABC_A * genABC_B) ^ k * genABC_A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

private theorem tail_eq_pathWord_one_to_four (k : ℕ) (w : ℤ) (ε : Bool) :
    (∃ m : ℕ,
      (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) =
        (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m) ∨
    (∃ m : ℕ, 1 ≤ m ∧
      (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) =
        (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m) ∨
    (∃ m : ℕ,
      (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) =
        (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m * genABC_A) ∨
    (∃ m : ℕ,
      (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ w * (if ε then genABC_A else 1) =
        (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m * genABC_C) := by
  have hAC_inv : (genABC_A * genABC_C)⁻¹ = genABC_C * genABC_A := by
    rw [mul_inv_rev, genABC_A_inv, genABC_C_inv]
  cases w with
  | ofNat m =>
    cases ε
    · exact Or.inl ⟨m, by simp⟩
    · exact Or.inr (Or.inr (Or.inl ⟨m, by simp⟩))
  | negSucc m =>
    have hzpow : (genABC_A * genABC_C) ^ Int.negSucc m = (genABC_C * genABC_A) ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow, hAC_inv]
    cases ε
    · refine Or.inr (Or.inl ⟨m + 1, by omega, ?_⟩)
      simp [hzpow]
    · refine Or.inr (Or.inr (Or.inr ⟨m, ?_⟩))
      change (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ Int.negSucc m * genABC_A =
        (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m * genABC_C
      rw [hzpow, pow_succ]
      simp only [mul_assoc, genABC_A_mul_self, mul_one]

/-- Every non-identity element $g \ne 1$ in $G_{ABC}$ equals one of the eight reduced Cayley-graph
path words:
1. $(AB)^k (AC)^m$ with $k + m \ge 1$,
2. $(AB)^k (CA)^m$ with $k + m \ge 1$,
3. $(AB)^k (AC)^m A$,
4. $(AB)^k (CA)^m C$,
5. $B (AB)^k (AC)^m$,
6. $B (AB)^k (CA)^m$,
7. $B (AB)^k (AC)^m A$, or
8. $B (AB)^k (CA)^m C$,
for non-negative integers $k, m \in \mathbb{N}$. -/
theorem eq_pathWord_of_ne_one_groupABC {g : GroupABC} (hg : g ≠ 1) :
    (∃ k m : ℕ, 1 ≤ k + m ∧ g = (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m) ∨
    (∃ k m : ℕ, 1 ≤ k + m ∧ g = (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m) ∨
    (∃ k m : ℕ, g = (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m * genABC_A) ∨
    (∃ k m : ℕ, g = (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m * genABC_C) ∨
    (∃ k m : ℕ, g = genABC_B * (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m) ∨
    (∃ k m : ℕ, g = genABC_B * (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m) ∨
    (∃ k m : ℕ,
      g = genABC_B * (genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ m * genABC_A) ∨
    (∃ k m : ℕ,
      g = genABC_B * (genABC_A * genABC_B) ^ k * (genABC_C * genABC_A) ^ m * genABC_C) := by
  obtain ⟨z, w, ε, rfl⟩ := exists_normalForm_groupABC g
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hg ⊢
    rcases tail_eq_pathWord_one_to_four k w ε with
      ⟨m, hm⟩ | ⟨m, hm1, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · refine Or.inl ⟨k, m, ?_, hm⟩
      by_contra hlt
      have hk0 : k = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hk0 hm0
      exact hg (by simpa using hm)
    · exact Or.inr (Or.inl ⟨k, m, by omega, hm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, m, hm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, m, hm⟩)))
  | negSucc k =>
    have hAB_neg :
        (genABC_A * genABC_B) ^ Int.negSucc k =
          genABC_B * (genABC_A * genABC_B) ^ k * genABC_A := by
      rw [zpow_negSucc, ← inv_pow, mul_inv_rev, genABC_A_inv, genABC_B_inv, pow_BA_succ]
    have hshift :
        (genABC_A * genABC_B) ^ Int.negSucc k * (genABC_A * genABC_C) ^ w *
            (if ε then genABC_A else 1) =
          genABC_B * ((genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ (-w) *
            (if !ε then genABC_A else 1)) := by
      rw [hAB_neg]
      calc genABC_B * (genABC_A * genABC_B) ^ k * genABC_A * (genABC_A * genABC_C) ^ w *
            (if ε then genABC_A else 1)
          = genABC_B * (genABC_A * genABC_B) ^ k *
              (genABC_A * (genABC_A * genABC_C) ^ w) * (if ε then genABC_A else 1) := by
                simp only [mul_assoc]
        _ = genABC_B * (genABC_A * genABC_B) ^ k *
              (genABC_A * genABC_C) ^ (-w) *
              (genABC_A * (if ε then genABC_A else 1)) := by
                rw [genABC_A_mul_zpow_AC]; simp only [mul_assoc]
        _ = genABC_B * ((genABC_A * genABC_B) ^ k * (genABC_A * genABC_C) ^ (-w) *
              (if !ε then genABC_A else 1)) := by
                rw [genABC_A_mul_cond]; simp only [mul_assoc]
    rcases tail_eq_pathWord_one_to_four k (-w) (!ε) with
      ⟨m, hm⟩ | ⟨m, _, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, m, by rw [hshift, hm]; simp only [mul_assoc]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, m, by rw [hshift, hm]; simp only [mul_assoc]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, m, by rw [hshift, hm]; simp only [mul_assoc]⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, m, by rw [hshift, hm]; simp only [mul_assoc]⟩))))))

/-! ### 2. Three-Active-State Mealy Automaton `automatonABC` over `Fin 3` -/

/-- Four-element state set $\{e, a, b, c\}$ of the Mealy automaton defining $G_{ABC}$, consisting
of the trivial state `.e` and three active states `.a`, `.b`, `.c`. -/
inductive StateABC : Type
  /-- Trivial state $e$ inducing the identity tree automorphism. -/
  | e : StateABC
  /-- First active state $a$ satisfying $a = (a, c, b)$. -/
  | a : StateABC
  /-- Second active state $b$ satisfying $b = (c, a, b)$. -/
  | b : StateABC
  /-- Third active state $c$ satisfying $c = (0\;1)(e, e, c)$. -/
  | c : StateABC
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `StateABC` enumerating `.e`, `.a`, `.b`, and `.c`. -/
instance instFintypeStateABC : Fintype StateABC where
  elems := ⟨[StateABC.e, StateABC.a, StateABC.b, StateABC.c], by decide⟩
  complete := by rintro (_ | _ | _ | _) <;> simp

@[simp, grind =]
theorem card_stateABC : Fintype.card StateABC = 4 := by decide

/-- Cardinality of the automaton state set `StateABC` as a `Nat.card`. -/
@[grind =]
theorem natCard_stateABC : Nat.card StateABC = 4 := by
  rw [Nat.card_eq_fintype_card, card_stateABC]

/-- Invertible Mealy automaton over `Fin 3` with state set `StateABC` given by the wreath
recursion $e = (e, e, e)$, $a = (a, c, b)$, $b = (c, a, b)$, and $c = (0\;1)(e, e, c)$. -/
def automatonABC : TreeAut.MealyAutomaton StateABC (Fin 3) where
  output
    | .e => 1
    | .a => 1
    | .b => 1
    | .c => Equiv.swap 0 1
  step
    | .e, _ => .e
    | .a, ⟨0, _⟩ => .a
    | .a, ⟨1, _⟩ => .c
    | .a, ⟨2, _⟩ => .b
    | .b, ⟨0, _⟩ => .c
    | .b, ⟨1, _⟩ => .a
    | .b, ⟨2, _⟩ => .b
    | .c, ⟨0, _⟩ => .e
    | .c, ⟨1, _⟩ => .e
    | .c, ⟨2, _⟩ => .c

@[simp, grind =]
theorem automatonABC_output_e : automatonABC.output .e = 1 := rfl

@[simp, grind =]
theorem automatonABC_output_a : automatonABC.output .a = 1 := rfl

@[simp, grind =]
theorem automatonABC_output_b : automatonABC.output .b = 1 := rfl

@[simp, grind =]
theorem automatonABC_output_c : automatonABC.output .c = Equiv.swap 0 1 := rfl

@[simp, grind =]
theorem automatonABC_step_e (x : Fin 3) : automatonABC.step .e x = .e := rfl

@[simp, grind =]
theorem automatonABC_step_a_zero : automatonABC.step .a 0 = .a := rfl

@[simp, grind =]
theorem automatonABC_step_a_one : automatonABC.step .a 1 = .c := rfl

@[simp, grind =]
theorem automatonABC_step_a_two : automatonABC.step .a 2 = .b := rfl

@[simp, grind =]
theorem automatonABC_step_b_zero : automatonABC.step .b 0 = .c := rfl

@[simp, grind =]
theorem automatonABC_step_b_one : automatonABC.step .b 1 = .a := rfl

@[simp, grind =]
theorem automatonABC_step_b_two : automatonABC.step .b 2 = .b := rfl

@[simp, grind =]
theorem automatonABC_step_c_zero : automatonABC.step .c 0 = .e := rfl

@[simp, grind =]
theorem automatonABC_step_c_one : automatonABC.step .c 1 = .e := rfl

@[simp, grind =]
theorem automatonABC_step_c_two : automatonABC.step .c 2 = .c := rfl

/-- The state `.e` of `automatonABC` induces the identity rooted tree automorphism. -/
@[simp, grind =]
theorem toTreeAut_automatonABC_e : automatonABC.toTreeAut .e = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [TreeAut.one_apply] at ih ⊢
    rw [TreeAut.MealyAutomaton.toTreeAut_cons, automatonABC_output_e, automatonABC_step_e,
      Equiv.Perm.one_apply, ih]

/-- Rooted tree automorphism $a \in \mathrm{Aut}(\{0, 1, 2\}^*)$ induced by state `.a` of
`automatonABC`, satisfying $a = (a, c, b)$. -/
def autABC_a : TreeAut (Fin 3) := automatonABC.toTreeAut .a

/-- Rooted tree automorphism $b \in \mathrm{Aut}(\{0, 1, 2\}^*)$ induced by state `.b` of
`automatonABC`, satisfying $b = (c, a, b)$. -/
def autABC_b : TreeAut (Fin 3) := automatonABC.toTreeAut .b

/-- Rooted tree automorphism $c \in \mathrm{Aut}(\{0, 1, 2\}^*)$ induced by state `.c` of
`automatonABC`, satisfying $c = (0\;1)(1, 1, c)$. -/
def autABC_c : TreeAut (Fin 3) := automatonABC.toTreeAut .c

theorem autABC_a_def : autABC_a = automatonABC.toTreeAut .a := rfl

theorem autABC_b_def : autABC_b = automatonABC.toTreeAut .b := rfl

theorem autABC_c_def : autABC_c = automatonABC.toTreeAut .c := rfl

@[simp, grind =]
theorem firstLevelPerm_autABC_a : autABC_a.firstLevelPerm = 1 := by
  rw [autABC_a_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut, automatonABC_output_a]

@[simp, grind =]
theorem firstLevelPerm_autABC_b : autABC_b.firstLevelPerm = 1 := by
  rw [autABC_b_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut, automatonABC_output_b]

@[simp, grind =]
theorem firstLevelPerm_autABC_c : autABC_c.firstLevelPerm = Equiv.swap 0 1 := by
  rw [autABC_c_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut, automatonABC_output_c]

@[simp, grind =]
theorem restrictLetter_autABC_a_zero : autABC_a.restrictLetter 0 = autABC_a := by
  rw [autABC_a_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_a_zero]

@[simp, grind =]
theorem restrictLetter_autABC_a_one : autABC_a.restrictLetter 1 = autABC_c := by
  rw [autABC_a_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_a_one,
    ← autABC_c_def]

@[simp, grind =]
theorem restrictLetter_autABC_a_two : autABC_a.restrictLetter 2 = autABC_b := by
  rw [autABC_a_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_a_two,
    ← autABC_b_def]

@[simp, grind =]
theorem restrictLetter_autABC_b_zero : autABC_b.restrictLetter 0 = autABC_c := by
  rw [autABC_b_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_b_zero,
    ← autABC_c_def]

@[simp, grind =]
theorem restrictLetter_autABC_b_one : autABC_b.restrictLetter 1 = autABC_a := by
  rw [autABC_b_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_b_one,
    ← autABC_a_def]

@[simp, grind =]
theorem restrictLetter_autABC_b_two : autABC_b.restrictLetter 2 = autABC_b := by
  rw [autABC_b_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_b_two]

@[simp, grind =]
theorem restrictLetter_autABC_c_zero : autABC_c.restrictLetter 0 = 1 := by
  rw [autABC_c_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_c_zero,
    toTreeAut_automatonABC_e]

@[simp, grind =]
theorem restrictLetter_autABC_c_one : autABC_c.restrictLetter 1 = 1 := by
  rw [autABC_c_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_c_one,
    toTreeAut_automatonABC_e]

@[simp, grind =]
theorem restrictLetter_autABC_c_two : autABC_c.restrictLetter 2 = autABC_c := by
  rw [autABC_c_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut, automatonABC_step_c_two]

/-- The state automorphism `autABC_c` is non-trivial since it swaps $0$ and $1$ at the root. -/
theorem autABC_c_ne_one : autABC_c ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun g : TreeAut (Fin 3) ↦ g.firstLevelPerm 0) h
  simp at h0

/-- The state automorphism `autABC_a` is non-trivial since its section at $1$ is `autABC_c`. -/
theorem autABC_a_ne_one : autABC_a ≠ 1 := fun h ↦
  autABC_c_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 1) h)

/-- The state automorphism `autABC_b` is non-trivial since its section at $0$ is `autABC_c`. -/
theorem autABC_b_ne_one : autABC_b ≠ 1 := fun h ↦
  autABC_c_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 0) h)

/-- The active state automorphisms `autABC_a` and `autABC_c` are distinct. -/
theorem autABC_a_ne_autABC_c : autABC_a ≠ autABC_c := fun h ↦ by
  have h0 := congrArg (fun g : TreeAut (Fin 3) ↦ g.firstLevelPerm 0) h
  simp at h0

/-- The active state automorphisms `autABC_b` and `autABC_c` are distinct. -/
theorem autABC_b_ne_autABC_c : autABC_b ≠ autABC_c := fun h ↦ by
  have h0 := congrArg (fun g : TreeAut (Fin 3) ↦ g.firstLevelPerm 0) h
  simp at h0

/-- The active state automorphisms `autABC_a` and `autABC_b` are distinct. -/
theorem autABC_a_ne_autABC_b : autABC_a ≠ autABC_b := fun h ↦
  autABC_a_ne_autABC_c (by simpa using congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 0) h)

/-- Distinct states of `automatonABC` induce distinct rooted tree automorphisms. -/
theorem injective_toTreeAut_automatonABC : Function.Injective automatonABC.toTreeAut := by
  have he_a : automatonABC.toTreeAut .e ≠ automatonABC.toTreeAut .a := by
    simpa [← autABC_a_def] using autABC_a_ne_one.symm
  have he_b : automatonABC.toTreeAut .e ≠ automatonABC.toTreeAut .b := by
    simpa [← autABC_b_def] using autABC_b_ne_one.symm
  have he_c : automatonABC.toTreeAut .e ≠ automatonABC.toTreeAut .c := by
    simpa [← autABC_c_def] using autABC_c_ne_one.symm
  intro q₁ q₂ h
  cases q₁ <;> cases q₂ <;> first
    | rfl
    | exact absurd h he_a | exact absurd h.symm he_a
    | exact absurd h he_b | exact absurd h.symm he_b
    | exact absurd h he_c | exact absurd h.symm he_c
    | exact absurd h autABC_a_ne_autABC_b | exact absurd h.symm autABC_a_ne_autABC_b
    | exact absurd h autABC_a_ne_autABC_c | exact absurd h.symm autABC_a_ne_autABC_c
    | exact absurd h autABC_b_ne_autABC_c | exact absurd h.symm autABC_b_ne_autABC_c

@[simp, grind =]
theorem toTreeAut_automatonABC_ne_one_iff {q : StateABC} :
    automatonABC.toTreeAut q ≠ 1 ↔ q = .a ∨ q = .b ∨ q = .c := by
  cases q with
  | e => simp
  | a => simpa [← autABC_a_def] using autABC_a_ne_one
  | b => simpa [← autABC_b_def] using autABC_b_ne_one
  | c => simpa [← autABC_c_def] using autABC_c_ne_one

/-- The set of active (non-identity) states of `automatonABC` is $\{.a, .b, .c\}$. -/
theorem activeStates_automatonABC :
    {q : StateABC | automatonABC.toTreeAut q ≠ 1} = {.a, .b, .c} := by
  ext q
  simp

/-- The finite set of active states of `automatonABC` has cardinality $3$. -/
@[simp, grind =]
theorem card_activeStatesFinset_automatonABC :
    ({StateABC.a, StateABC.b, StateABC.c} : Finset StateABC).card = 3 := by
  decide

/-- The automaton `automatonABC` has exactly $3$ active states. -/
theorem natCard_activeStates_automatonABC :
    Nat.card {q : StateABC | automatonABC.toTreeAut q ≠ 1} = 3 := by
  let f : Fin 3 ≃ {q : StateABC | automatonABC.toTreeAut q ≠ 1} :=
    { toFun
        | ⟨0, _⟩ => ⟨.a, by simp⟩
        | ⟨1, _⟩ => ⟨.b, by simp⟩
        | ⟨2, _⟩ => ⟨.c, by simp⟩
      invFun := fun q ↦ match q.1, q.2 with
        | .a, _ => 0
        | .b, _ => 1
        | .c, _ => 2
        | .e, h => False.elim ((toTreeAut_automatonABC_ne_one_iff.mp h).elim
            StateABC.noConfusion fun h' ↦ h'.elim StateABC.noConfusion StateABC.noConfusion)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨q, hq⟩ ↦ by
        rcases toTreeAut_automatonABC_ne_one_iff.mp hq with rfl | rfl | rfl <;> rfl }
  simpa using (Nat.card_congr f).symm

/-- The state-automorphism set of `automatonABC` is $\{1, a, b, c\}$. -/
theorem stateSet_automatonABC :
    automatonABC.stateSet = {1, autABC_a, autABC_b, autABC_c} := by
  ext g
  simp only [TreeAut.MealyAutomaton.mem_stateSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | _ | _ | _, rfl⟩
    · exact Or.inl toTreeAut_automatonABC_e
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.e, toTreeAut_automatonABC_e⟩
    · exact ⟨.a, rfl⟩
    · exact ⟨.b, rfl⟩
    · exact ⟨.c, rfl⟩

/-- The automaton group of `automatonABC` is generated by the three active state automorphisms
`autABC_a`, `autABC_b`, and `autABC_c`. -/
theorem automatonGroup_automatonABC_eq_closure :
    automatonABC.automatonGroup = Subgroup.closure {autABC_a, autABC_b, autABC_c} := by
  rw [TreeAut.MealyAutomaton.automatonGroup_def, stateSet_automatonABC]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure hg
  · exact Subgroup.closure_mono (Set.subset_insert 1 _)

/-- State automorphism `autABC_a` belongs to `automatonABC.automatonGroup`. -/
theorem autABC_a_mem_automatonGroup : autABC_a ∈ automatonABC.automatonGroup :=
  automatonABC.toTreeAut_mem_automatonGroup .a

/-- State automorphism `autABC_b` belongs to `automatonABC.automatonGroup`. -/
theorem autABC_b_mem_automatonGroup : autABC_b ∈ automatonABC.automatonGroup :=
  automatonABC.toTreeAut_mem_automatonGroup .b

/-- State automorphism `autABC_c` belongs to `automatonABC.automatonGroup`. -/
theorem autABC_c_mem_automatonGroup : autABC_c ∈ automatonABC.automatonGroup :=
  automatonABC.toTreeAut_mem_automatonGroup .c

private theorem swap_zero_one_apply_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

/-- Relation $c^2 = 1$ in `TreeAut (Fin 3)` for `automatonABC`. -/
@[simp, grind =]
theorem autABC_c_sq : autABC_c ^ 2 = 1 := by
  rw [sq]
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [TreeAut.mul_apply, TreeAut.one_apply] at ih ⊢
    fin_cases x
    · simp
    · simp
    · simp [swap_zero_one_apply_two, ih]

@[simp, grind =]
theorem autABC_c_mul_self : autABC_c * autABC_c = 1 := mul_self_of_sq_eq_one autABC_c_sq

private theorem autABC_c_apply_self (v : List (Fin 3)) : autABC_c (autABC_c v) = v := by
  have h := DFunLike.congr_fun autABC_c_mul_self v
  rwa [TreeAut.mul_apply, TreeAut.one_apply] at h

private theorem autABC_a_b_mul_self_aux (w : List (Fin 3)) :
    autABC_a (autABC_a w) = w ∧ autABC_b (autABC_b w) = w := by
  induction w with
  | nil => simp
  | cons x u ih =>
    fin_cases x
    · exact ⟨by simp [ih.1], by simp [autABC_c_apply_self u]⟩
    · exact ⟨by simp [autABC_c_apply_self u], by simp [ih.1]⟩
    · exact ⟨by simp [ih.2], by simp [ih.2]⟩

/-- Relation $a^2 = 1$ in `TreeAut (Fin 3)` for `automatonABC`. -/
@[simp, grind =]
theorem autABC_a_sq : autABC_a ^ 2 = 1 := by
  rw [sq]
  ext1 w
  exact (autABC_a_b_mul_self_aux w).1

/-- Relation $b^2 = 1$ in `TreeAut (Fin 3)` for `automatonABC`. -/
@[simp, grind =]
theorem autABC_b_sq : autABC_b ^ 2 = 1 := by
  rw [sq]
  ext1 w
  exact (autABC_a_b_mul_self_aux w).2

@[simp, grind =]
theorem autABC_a_mul_self : autABC_a * autABC_a = 1 := mul_self_of_sq_eq_one autABC_a_sq

@[simp, grind =]
theorem autABC_b_mul_self : autABC_b * autABC_b = 1 := mul_self_of_sq_eq_one autABC_b_sq

@[simp, grind =]
theorem autABC_a_inv : autABC_a⁻¹ = autABC_a := inv_eq_self_of_sq_eq_one autABC_a_sq

@[simp, grind =]
theorem autABC_b_inv : autABC_b⁻¹ = autABC_b := inv_eq_self_of_sq_eq_one autABC_b_sq

@[simp, grind =]
theorem autABC_c_inv : autABC_c⁻¹ = autABC_c := inv_eq_self_of_sq_eq_one autABC_c_sq

/-- Relation $(abc)^2 = 1$ in `TreeAut (Fin 3)` for `automatonABC`. -/
@[simp, grind =]
theorem autABC_abc_sq : (autABC_a * autABC_b * autABC_c) ^ 2 = 1 := by
  have ha : ∀ v : List (Fin 3), autABC_a (autABC_a v) = v := fun v ↦ (autABC_a_b_mul_self_aux v).1
  have hb : ∀ v : List (Fin 3), autABC_b (autABC_b v) = v := fun v ↦ (autABC_a_b_mul_self_aux v).2
  have hstep : ∀ v : List (Fin 3),
      (autABC_a * autABC_b * autABC_c) (2 :: v) = 2 :: autABC_c v := fun v ↦ by
    rw [TreeAut.mul_apply, TreeAut.mul_apply, TreeAut.apply_cons, firstLevelPerm_autABC_c,
      swap_zero_one_apply_two, restrictLetter_autABC_c_two, TreeAut.apply_cons,
      firstLevelPerm_autABC_b, Equiv.Perm.one_apply, restrictLetter_autABC_b_two,
      TreeAut.apply_cons, firstLevelPerm_autABC_a, Equiv.Perm.one_apply,
      restrictLetter_autABC_a_two, hb]
  rw [sq]
  ext1 w
  cases w with
  | nil => simp
  | cons x u =>
    fin_cases x
    · simp [autABC_c_apply_self, ha]
    · simp [autABC_c_apply_self, ha]
    · change (autABC_a * autABC_b * autABC_c) ((autABC_a * autABC_b * autABC_c) (2 :: u)) = 2 :: u
      rw [hstep u, hstep (autABC_c u), autABC_c_apply_self]

/-- Dual order relation $(cba)^2 = 1$ in `TreeAut (Fin 3)` for `automatonABC`. -/
@[simp, grind =]
theorem autABC_cba_sq : (autABC_c * autABC_b * autABC_a) ^ 2 = 1 := by
  have hinv : autABC_c * autABC_b * autABC_a = (autABC_a * autABC_b * autABC_c)⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rw [hinv, inv_pow, autABC_abc_sq, inv_one]

/-! ### 3. Non-Triviality of Powers and Path Word Families -/

private theorem restrictLetter_pow_of_fix {X : Type*} {g : TreeAut X} {x : X}
    (hx : g.firstLevelPerm x = x) (n : ℕ) :
    (g ^ n).restrictLetter x = (g.restrictLetter x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, TreeAut.restrictLetter_mul, hx, ih, pow_succ]

private theorem firstLevelPerm_pow_apply_of_fix {X : Type*} {g : TreeAut X} {x : X}
    (hx : g.firstLevelPerm x = x) (n : ℕ) :
    (g ^ n).firstLevelPerm x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, TreeAut.firstLevelPerm_mul, Equiv.Perm.mul_apply, hx, ih]

private theorem swap_zero_one_sq_fin3 :
    (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by
  rw [sq, Equiv.swap_mul_self]

private theorem pow_odd_ne_one_of_firstLevelPerm_swap {g : TreeAut (Fin 3)}
    (hg : g.firstLevelPerm = Equiv.swap 0 1) (k : ℕ) :
    g ^ (2 * k + 1) ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun f : TreeAut (Fin 3) ↦ f.firstLevelPerm 0) h
  rw [TreeAut.firstLevelPerm_pow, hg, pow_add, pow_mul, swap_zero_one_sq_fin3, one_pow, one_mul,
    pow_one, TreeAut.firstLevelPerm_one] at h0
  simp at h0

private theorem firstLevelPerm_autABC_ac_sq :
    ((autABC_a * autABC_c) ^ 2).firstLevelPerm = 1 := by
  rw [TreeAut.firstLevelPerm_pow, TreeAut.firstLevelPerm_mul, firstLevelPerm_autABC_a,
    firstLevelPerm_autABC_c, one_mul, swap_zero_one_sq_fin3]

private theorem restrictLetter_autABC_ac_sq_zero :
    ((autABC_a * autABC_c) ^ 2).restrictLetter 0 = autABC_a * autABC_c := by
  rw [sq, TreeAut.restrictLetter_mul]
  simp

private theorem firstLevelPerm_autABC_bc_sq :
    ((autABC_b * autABC_c) ^ 2).firstLevelPerm = 1 := by
  rw [TreeAut.firstLevelPerm_pow, TreeAut.firstLevelPerm_mul, firstLevelPerm_autABC_b,
    firstLevelPerm_autABC_c, one_mul, swap_zero_one_sq_fin3]

private theorem restrictLetter_autABC_bc_sq_one :
    ((autABC_b * autABC_c) ^ 2).restrictLetter 1 = autABC_a * autABC_c := by
  rw [sq, TreeAut.restrictLetter_mul]
  simp

/-- Every positive power $(ac)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_ac_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_a * autABC_c) ^ n ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · intro h
      have hk : 1 ≤ k := by omega
      have hfix : ((autABC_a * autABC_c) ^ 2).firstLevelPerm 0 = 0 := by
        rw [firstLevelPerm_autABC_ac_sq]; rfl
      have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 0) h
      rw [pow_mul, restrictLetter_pow_of_fix hfix, restrictLetter_autABC_ac_sq_zero,
        TreeAut.one_restrictLetter] at hsec
      exact ih k (by omega) hk hsec
    · exact pow_odd_ne_one_of_firstLevelPerm_swap (by simp) k

/-- Every positive power $(ca)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_ca_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_c * autABC_a) ^ n ≠ 1 := by
  have hinv : autABC_c * autABC_a = (autABC_a * autABC_c)⁻¹ := by simp [mul_inv_rev]
  rw [hinv, inv_pow, ne_eq, inv_eq_one]
  exact autABC_ac_pow_ne_one hn

/-- Every positive power $(ab)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_ab_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_a * autABC_b) ^ n ≠ 1 := fun h ↦ by
  have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 0) h
  rw [restrictLetter_pow_of_fix (by simp), TreeAut.restrictLetter_mul, firstLevelPerm_autABC_b,
    Equiv.Perm.one_apply, restrictLetter_autABC_a_zero, restrictLetter_autABC_b_zero,
    TreeAut.one_restrictLetter] at hsec
  exact autABC_ac_pow_ne_one hn hsec

/-- Every positive power $(ba)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_ba_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_b * autABC_a) ^ n ≠ 1 := by
  have hinv : autABC_b * autABC_a = (autABC_a * autABC_b)⁻¹ := by simp [mul_inv_rev]
  rw [hinv, inv_pow, ne_eq, inv_eq_one]
  exact autABC_ab_pow_ne_one hn

/-- Every positive power $(bc)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_bc_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_b * autABC_c) ^ n ≠ 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · intro h
    have hk : 1 ≤ k := by omega
    have hfix : ((autABC_b * autABC_c) ^ 2).firstLevelPerm 1 = 1 := by
      rw [firstLevelPerm_autABC_bc_sq]; rfl
    have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 1) h
    rw [pow_mul, restrictLetter_pow_of_fix hfix, restrictLetter_autABC_bc_sq_one,
      TreeAut.one_restrictLetter] at hsec
    exact autABC_ac_pow_ne_one hk hsec
  · exact pow_odd_ne_one_of_firstLevelPerm_swap (by simp) k

/-- Every positive power $(cb)^n$ ($n \ge 1$) is non-trivial in `TreeAut (Fin 3)`. -/
theorem autABC_cb_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : (autABC_c * autABC_b) ^ n ≠ 1 := by
  have hinv : autABC_c * autABC_b = (autABC_b * autABC_c)⁻¹ := by simp [mul_inv_rev]
  rw [hinv, inv_pow, ne_eq, inv_eq_one]
  exact autABC_bc_pow_ne_one hn

private theorem invol_mul_pow_mul_ne_one {G : Type*} [Group G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (m : ℕ) :
    (x * y) ^ m * x ≠ 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simpa using hx1
    | 1 =>
      intro h
      have h1 : x * y * x⁻¹ = 1 := by
        rw [inv_eq_self_of_sq_eq_one hx]
        simpa using h
      rw [mul_inv_eq_one, mul_eq_left] at h1
      exact hy1 h1
    | m + 2 =>
      intro h
      have hconj : (x * y) * ((x * y) ^ m * x) * (x * y)⁻¹ = (x * y) ^ (m + 2) * x := by
        have hinv : (x * y)⁻¹ = y * x := by
          rw [mul_inv_rev, inv_eq_self_of_sq_eq_one hx, inv_eq_self_of_sq_eq_one hy]
        rw [hinv, pow_succ', pow_succ]
        simp only [mul_assoc]
      rw [← hconj, mul_inv_eq_one, mul_eq_left] at h
      exact ih m (by omega) h

private theorem restrictLetter_autABC_ab_pow_two (k : ℕ) :
    ((autABC_a * autABC_b) ^ k).restrictLetter 2 = 1 := by
  rw [restrictLetter_pow_of_fix (by simp), TreeAut.restrictLetter_mul, firstLevelPerm_autABC_b,
    Equiv.Perm.one_apply, restrictLetter_autABC_a_two, restrictLetter_autABC_b_two,
    autABC_b_mul_self, one_pow]

private theorem firstLevelPerm_autABC_ac_pow_two (m : ℕ) :
    ((autABC_a * autABC_c) ^ m).firstLevelPerm 2 = 2 :=
  firstLevelPerm_pow_apply_of_fix (by simp [swap_zero_one_apply_two]) m

private theorem restrictLetter_autABC_ac_pow_two (m : ℕ) :
    ((autABC_a * autABC_c) ^ m).restrictLetter 2 = (autABC_b * autABC_c) ^ m := by
  rw [restrictLetter_pow_of_fix (by simp [swap_zero_one_apply_two]), TreeAut.restrictLetter_mul,
    firstLevelPerm_autABC_c, swap_zero_one_apply_two, restrictLetter_autABC_a_two,
    restrictLetter_autABC_c_two]

private theorem firstLevelPerm_autABC_ca_pow_two (m : ℕ) :
    ((autABC_c * autABC_a) ^ m).firstLevelPerm 2 = 2 :=
  firstLevelPerm_pow_apply_of_fix (by simp [swap_zero_one_apply_two]) m

private theorem restrictLetter_autABC_ca_pow_two (m : ℕ) :
    ((autABC_c * autABC_a) ^ m).restrictLetter 2 = (autABC_c * autABC_b) ^ m := by
  rw [restrictLetter_pow_of_fix (by simp [swap_zero_one_apply_two]), TreeAut.restrictLetter_mul,
    firstLevelPerm_autABC_a, Equiv.Perm.one_apply, restrictLetter_autABC_c_two,
    restrictLetter_autABC_a_two]

/-- Non-triviality of path word family `[1]`: $(ab)^k (ac)^m \ne 1$ whenever $k + m \ge 1$. -/
theorem autABC_pathWord_one_ne_one {k m : ℕ} (hkm : 1 ≤ k + m) :
    (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m ≠ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using autABC_ab_pow_ne_one (by omega)
  · intro h
    have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 2) h
    rw [TreeAut.restrictLetter_mul, firstLevelPerm_autABC_ac_pow_two,
      restrictLetter_autABC_ab_pow_two, restrictLetter_autABC_ac_pow_two, one_mul,
      TreeAut.one_restrictLetter] at hsec
    exact autABC_bc_pow_ne_one hm hsec

/-- Non-triviality of path word family `[2]`: $(ab)^k (ca)^m \ne 1$ whenever $k + m \ge 1$. -/
theorem autABC_pathWord_two_ne_one {k m : ℕ} (hkm : 1 ≤ k + m) :
    (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ m ≠ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using autABC_ab_pow_ne_one (by omega)
  · intro h
    have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 2) h
    rw [TreeAut.restrictLetter_mul, firstLevelPerm_autABC_ca_pow_two,
      restrictLetter_autABC_ab_pow_two, restrictLetter_autABC_ca_pow_two, one_mul,
      TreeAut.one_restrictLetter] at hsec
    exact autABC_cb_pow_ne_one hm hsec

/-- Non-triviality of path word family `[3]`: $(ab)^k (ac)^m a \ne 1$ for all $k, m \in \mathbb{N}$.
-/
theorem autABC_pathWord_three_ne_one (k m : ℕ) :
    (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m * autABC_a ≠ 1 := fun h ↦ by
  have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 2) h
  rw [TreeAut.restrictLetter_mul, firstLevelPerm_autABC_a, Equiv.Perm.one_apply,
    TreeAut.restrictLetter_mul, firstLevelPerm_autABC_ac_pow_two,
    restrictLetter_autABC_ab_pow_two, restrictLetter_autABC_ac_pow_two,
    restrictLetter_autABC_a_two, one_mul, TreeAut.one_restrictLetter] at hsec
  exact invol_mul_pow_mul_ne_one autABC_b_sq autABC_c_sq autABC_b_ne_one autABC_c_ne_one m hsec

/-- Non-triviality of path word family `[4]`: $(ab)^k (ca)^m c \ne 1$ for all $k, m \in \mathbb{N}$.
-/
theorem autABC_pathWord_four_ne_one (k m : ℕ) :
    (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ m * autABC_c ≠ 1 := fun h ↦ by
  have hsec := congrArg (fun g : TreeAut (Fin 3) ↦ g.restrictLetter 2) h
  rw [TreeAut.restrictLetter_mul, firstLevelPerm_autABC_c, swap_zero_one_apply_two,
    TreeAut.restrictLetter_mul, firstLevelPerm_autABC_ca_pow_two,
    restrictLetter_autABC_ab_pow_two, restrictLetter_autABC_ca_pow_two,
    restrictLetter_autABC_c_two, one_mul, TreeAut.one_restrictLetter] at hsec
  exact invol_mul_pow_mul_ne_one autABC_c_sq autABC_b_sq autABC_c_ne_one autABC_b_ne_one m hsec

/-- Non-triviality of path word family `[5]`: $b (ab)^k (ac)^m \ne 1$ for all $k, m \in \mathbb{N}$.
-/
theorem autABC_pathWord_five_ne_one (k m : ℕ) :
    autABC_b * (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m ≠ 1 := fun h ↦ by
  apply autABC_pathWord_three_ne_one (k + 1) m
  calc (autABC_a * autABC_b) ^ (k + 1) * (autABC_a * autABC_c) ^ m * autABC_a
      = autABC_a * (autABC_b * (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m) *
          autABC_a := by rw [pow_succ']; simp only [mul_assoc]
    _ = autABC_a * 1 * autABC_a := by rw [h]
    _ = 1 := by simp

/-- Non-triviality of path word family `[6]`: $b (ab)^k (ca)^m \ne 1$ for all $k, m \in \mathbb{N}$.
-/
theorem autABC_pathWord_six_ne_one (k m : ℕ) :
    autABC_b * (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ m ≠ 1 := fun h ↦ by
  cases m with
  | zero =>
    apply autABC_pathWord_three_ne_one (k + 1) 0
    calc (autABC_a * autABC_b) ^ (k + 1) * (autABC_a * autABC_c) ^ 0 * autABC_a
        = autABC_a * (autABC_b * (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ 0) *
            autABC_a := by rw [pow_succ']; simp [mul_assoc]
      _ = autABC_a * 1 * autABC_a := by rw [h]
      _ = 1 := by simp
  | succ m =>
    apply autABC_pathWord_four_ne_one (k + 1) m
    calc (autABC_a * autABC_b) ^ (k + 1) * (autABC_c * autABC_a) ^ m * autABC_c
        = autABC_a * (autABC_b * (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ (m + 1)) *
            autABC_a := by
              rw [pow_succ', pow_succ]
              simp only [mul_assoc, autABC_a_mul_self, mul_one]
      _ = autABC_a * 1 * autABC_a := by rw [h]
      _ = 1 := by simp

/-- Non-triviality of path word family `[7]`: $b (ab)^k (ac)^m a \ne 1$ for all
$k, m \in \mathbb{N}$. -/
theorem autABC_pathWord_seven_ne_one (k m : ℕ) :
    autABC_b * (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m * autABC_a ≠ 1 := fun h ↦ by
  apply autABC_pathWord_one_ne_one (k := k + 1) (m := m) (by omega)
  calc (autABC_a * autABC_b) ^ (k + 1) * (autABC_a * autABC_c) ^ m
      = autABC_a *
          (autABC_b * (autABC_a * autABC_b) ^ k * (autABC_a * autABC_c) ^ m * autABC_a) *
          autABC_a := by
            rw [pow_succ']
            simp only [mul_assoc, autABC_a_mul_self, mul_one]
    _ = autABC_a * 1 * autABC_a := by rw [h]
    _ = 1 := by simp

/-- Non-triviality of path word family `[8]`: $b (ab)^k (ca)^m c \ne 1$ for all
$k, m \in \mathbb{N}$. -/
theorem autABC_pathWord_eight_ne_one (k m : ℕ) :
    autABC_b * (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ m * autABC_c ≠ 1 := fun h ↦ by
  apply autABC_pathWord_two_ne_one (k := k + 1) (m := m + 1) (by omega)
  calc (autABC_a * autABC_b) ^ (k + 1) * (autABC_c * autABC_a) ^ (m + 1)
      = autABC_a *
          (autABC_b * (autABC_a * autABC_b) ^ k * (autABC_c * autABC_a) ^ m * autABC_c) *
          autABC_a := by
            rw [pow_succ', pow_succ]
            simp only [mul_assoc]
    _ = autABC_a * 1 * autABC_a := by rw [h]
    _ = 1 := by simp

/-! ### 4. Canonical Isomorphism `GroupABC ≃* automatonABC.automatonGroup` and Infinitude -/

/-- Canonical group homomorphism $G_{ABC} \to \mathrm{Aut}(\{0, 1, 2\}^*)$ sending
$A \mapsto a$, $B \mapsto b$, and $C \mapsto c$. -/
def groupABCToTreeAut : GroupABC →* TreeAut (Fin 3) :=
  liftGroupABC autABC_a autABC_b autABC_c autABC_a_sq autABC_b_sq autABC_c_sq autABC_abc_sq

theorem groupABCToTreeAut_def :
    groupABCToTreeAut =
      liftGroupABC autABC_a autABC_b autABC_c autABC_a_sq autABC_b_sq autABC_c_sq autABC_abc_sq :=
  rfl

@[simp, grind =]
theorem groupABCToTreeAut_genABC_A : groupABCToTreeAut genABC_A = autABC_a :=
  liftGroupABC_genABC_A _ _ _ _ _ _ _

@[simp, grind =]
theorem groupABCToTreeAut_genABC_B : groupABCToTreeAut genABC_B = autABC_b :=
  liftGroupABC_genABC_B _ _ _ _ _ _ _

@[simp, grind =]
theorem groupABCToTreeAut_genABC_C : groupABCToTreeAut genABC_C = autABC_c :=
  liftGroupABC_genABC_C _ _ _ _ _ _ _

/-- The canonical homomorphism `groupABCToTreeAut` is injective: `automatonABC` satisfies no extra
relations beyond $A^2 = B^2 = C^2 = (ABC)^2 = 1$. -/
theorem injective_groupABCToTreeAut : Function.Injective groupABCToTreeAut := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  rcases eq_pathWord_of_ne_one_groupABC hne with
      ⟨k, m, hkm, rfl⟩ | ⟨k, m, hkm, rfl⟩ | ⟨k, m, rfl⟩ | ⟨k, m, rfl⟩ |
      ⟨k, m, rfl⟩ | ⟨k, m, rfl⟩ | ⟨k, m, rfl⟩ | ⟨k, m, rfl⟩ <;>
    simp only [map_mul, map_pow, groupABCToTreeAut_genABC_A, groupABCToTreeAut_genABC_B,
      groupABCToTreeAut_genABC_C] at hg
  · exact autABC_pathWord_one_ne_one hkm hg
  · exact autABC_pathWord_two_ne_one hkm hg
  · exact autABC_pathWord_three_ne_one k m hg
  · exact autABC_pathWord_four_ne_one k m hg
  · exact autABC_pathWord_five_ne_one k m hg
  · exact autABC_pathWord_six_ne_one k m hg
  · exact autABC_pathWord_seven_ne_one k m hg
  · exact autABC_pathWord_eight_ne_one k m hg

/-- The image of `groupABCToTreeAut` equals the automaton group `automatonABC.automatonGroup`. -/
theorem range_groupABCToTreeAut :
    groupABCToTreeAut.range = automatonABC.automatonGroup := by
  rw [← Subgroup.map_top, ← PresentedGroup.closure_range_of relsABC, MonoidHom.map_closure,
    automatonGroup_automatonABC_eq_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | _ | _, rfl⟩
    · exact Or.inl groupABCToTreeAut_genABC_A
    · exact Or.inr (Or.inl groupABCToTreeAut_genABC_B)
    · exact Or.inr (Or.inr groupABCToTreeAut_genABC_C)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.A, groupABCToTreeAut_genABC_A⟩
    · exact ⟨.B, groupABCToTreeAut_genABC_B⟩
    · exact ⟨.C, groupABCToTreeAut_genABC_C⟩

/-- Codomain restriction of `groupABCToTreeAut` onto `automatonABC.automatonGroup`. -/
def groupABCToAutomatonGroup : GroupABC →* automatonABC.automatonGroup :=
  groupABCToTreeAut.codRestrict automatonABC.automatonGroup fun g ↦
    range_groupABCToTreeAut ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩

@[simp, grind =]
theorem coe_groupABCToAutomatonGroup (g : GroupABC) :
    (groupABCToAutomatonGroup g : TreeAut (Fin 3)) = groupABCToTreeAut g := rfl

/-- Canonical group isomorphism $G_{ABC} \simeq_* \langle a, b, c \rangle$ identifying the
presented group $G_{ABC}$ with the automaton group of `automatonABC` over `Fin 3`. -/
noncomputable def groupABCIsoAutomatonGroup : GroupABC ≃* automatonABC.automatonGroup :=
  MulEquiv.ofBijective groupABCToAutomatonGroup
    ⟨fun g₁ g₂ h ↦ injective_groupABCToTreeAut (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       rw [← range_groupABCToTreeAut] at hy
       obtain ⟨g, rfl⟩ := hy
       exact ⟨g, rfl⟩⟩

@[simp, grind =]
theorem coe_groupABCIsoAutomatonGroup (g : GroupABC) :
    (groupABCIsoAutomatonGroup g : TreeAut (Fin 3)) = groupABCToTreeAut g := rfl

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_genABC_A :
    groupABCIsoAutomatonGroup genABC_A = ⟨autABC_a, autABC_a_mem_automatonGroup⟩ :=
  Subtype.ext groupABCToTreeAut_genABC_A

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_genABC_B :
    groupABCIsoAutomatonGroup genABC_B = ⟨autABC_b, autABC_b_mem_automatonGroup⟩ :=
  Subtype.ext groupABCToTreeAut_genABC_B

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_genABC_C :
    groupABCIsoAutomatonGroup genABC_C = ⟨autABC_c, autABC_c_mem_automatonGroup⟩ :=
  Subtype.ext groupABCToTreeAut_genABC_C

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_symm_autABC_a :
    groupABCIsoAutomatonGroup.symm ⟨autABC_a, autABC_a_mem_automatonGroup⟩ = genABC_A :=
  groupABCIsoAutomatonGroup.symm_apply_eq.mpr groupABCIsoAutomatonGroup_genABC_A.symm

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_symm_autABC_b :
    groupABCIsoAutomatonGroup.symm ⟨autABC_b, autABC_b_mem_automatonGroup⟩ = genABC_B :=
  groupABCIsoAutomatonGroup.symm_apply_eq.mpr groupABCIsoAutomatonGroup_genABC_B.symm

@[simp, grind =]
theorem groupABCIsoAutomatonGroup_symm_autABC_c :
    groupABCIsoAutomatonGroup.symm ⟨autABC_c, autABC_c_mem_automatonGroup⟩ = genABC_C :=
  groupABCIsoAutomatonGroup.symm_apply_eq.mpr groupABCIsoAutomatonGroup_genABC_C.symm

/-- The product $ab$ has infinite order in `TreeAut (Fin 3)`. -/
theorem not_isOfFinOrder_autABC_ab : ¬ IsOfFinOrder (autABC_a * autABC_b) := fun hfin ↦
  autABC_ab_pow_ne_one (orderOf_pos_iff.mpr hfin) (pow_orderOf_eq_one (autABC_a * autABC_b))

/-- The automaton group `automatonABC.automatonGroup` generated by `automatonABC` is infinite. -/
instance instInfiniteAutomatonGroupABC : Infinite automatonABC.automatonGroup := by
  let x : automatonABC.automatonGroup :=
    ⟨autABC_a * autABC_b,
      Subgroup.mul_mem _ autABC_a_mem_automatonGroup autABC_b_mem_automatonGroup⟩
  refine Infinite.of_injective (fun n : ℕ ↦ x ^ n) fun i j hij ↦ ?_
  have hval : (autABC_a * autABC_b) ^ i = (autABC_a * autABC_b) ^ j := congrArg Subtype.val hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hsub : (autABC_a * autABC_b) ^ (j - i) = 1 := by
      apply mul_left_cancel (a := (autABC_a * autABC_b) ^ i)
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt), mul_one, hval]
    exact autABC_ab_pow_ne_one (by omega) hsub
  · rfl
  · exfalso
    have hsub : (autABC_a * autABC_b) ^ (i - j) = 1 := by
      apply mul_left_cancel (a := (autABC_a * autABC_b) ^ j)
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt), mul_one, hval]
    exact autABC_ab_pow_ne_one (by omega) hsub

/-- The presented group $G_{ABC}$ is infinite. -/
instance instInfiniteGroupABC : Infinite GroupABC :=
  Infinite.of_injective groupABCIsoAutomatonGroup.symm groupABCIsoAutomatonGroup.symm.injective

/-- The presented group $G_{ABC} = \langle A, B, C \mid A^2, B^2, C^2, (ABC)^2 \rangle$ is realized
by a finite invertible Mealy automaton over `Fin 3` having exactly $3$ active states whose state
automorphisms correspond under a group isomorphism $G_{ABC} \simeq_* M.\mathrm{automatonGroup}$ to
the generators $A, B, C$. -/
theorem exists_three_active_state_automaton_groupABC :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
      (M : TreeAut.MealyAutomaton Q (Fin 3))
      (qA qB qC : Q)
      (e : GroupABC ≃* M.automatonGroup),
      Nat.card {q : Q | M.toTreeAut q ≠ 1} = 3 ∧
      {q : Q | M.toTreeAut q ≠ 1} = {qA, qB, qC} ∧
      (e genABC_A : TreeAut (Fin 3)) = M.toTreeAut qA ∧
      (e genABC_B : TreeAut (Fin 3)) = M.toTreeAut qB ∧
      (e genABC_C : TreeAut (Fin 3)) = M.toTreeAut qC :=
  ⟨StateABC, inferInstance, inferInstance, automatonABC, .a, .b, .c,
    groupABCIsoAutomatonGroup, natCard_activeStates_automatonABC,
    activeStates_automatonABC, groupABCToTreeAut_genABC_A,
    groupABCToTreeAut_genABC_B, groupABCToTreeAut_genABC_C⟩

end Papers.arxiv_1811_02115
