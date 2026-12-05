module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Gonzalo G. de
   Polavieja, "Algebraic Machine Learning", arXiv:1803.05252 (v1),
   https://arxiv.org/abs/1803.05252. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_05252.Defs
public import Papers.arxiv_1803_05252.CrossingAndReduction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Algebraic Machine Learning: Exact Atomizations, Map Index, and Toy Vertical-Bar Models

Formalization of the running $2 \times 2$ vertical-bar embedding, general $M \times N$ exact
atomization, $15 \times 15$ approximate atom-count threshold, and Appendix D first-order CNF map
index and inverse-atom intersection theorem from `arXiv:1803.05252v1` (*Algebraic Machine Learning*
by Fernando Martin-Maroto and Gonzalo G. de Polavieja; pinned to
`main.tex`).

## Main declarations

- **Section 1 (Toy $2 \times 2$ vertical-bar embedding)**: `ToyConst`, `toyRelSet`,
  `toySparseModel`, `toySparsePlusBetaSystem`, `toySparsePlusBeta_traceReduction`,
  `toyFourAtomModel`, `toyFourAtomModel_classifies_image`, `toyFreest16Model`,
  `toyLeastFreeModel`, `toyFreest16_strictlyFreer_fourAtom`,
  `toyFreest16_strictlyFreer_leastFree`, and `freestPosModel_models_toyRelSet`.
- **Section 2 ($M \times N$ vertical-bar exact atomization)**:
  `exists_forall_iff_forall_exists_fun`, `forall_exists_iff_exists_forall_fun`, `BarConst`,
  `exactBarModel`, `exactBarModel_atoms_card`, `exactBarModel_classifies_image`.
- **Section 3 ($15 \times 15$ approximate solution bound)**: `approx_bar_15_30_lt`,
  `approx_bar_15_29_gt`, `approx_bar_15_threshold_iff`, `approx_bar_15_log_iff`.
- **Section 4 (Appendix D general exact atomizations & inverse-atom intersection)**:
  `mapIndexProdEquiv`, `mapIndexCurryEquiv`, `indexExtend_conj_disj`, `ClauseLit`,
  `fiveQuantDirect`, `fiveQuantDirect_cnf_iff`, `fiveQuantInverse_cnf_iff`,
  `directAtomConsts`, `inverseAtomConsts`, `fiveQuant_atom_and_clause_cards`,
  and `inverseAtomIntersection`.

## Source correspondence

- `main.tex` Sections 2.1--2.9, 3.1--3.4 (Eqs. (16), (18), (25), (32), Figures 1--3), and
  Appendix D (Eq. (75)).

## Formalization notes

None in the main theorems of this module. Minor source-text index/connective typos
(`main.tex:5141, 5143`, Eq. (25) at `main.tex:5840-5844`, Eq. (75) at `main.tex:7247-7251`) and
decimal rounding (`29.9` in Eq. (32) at `main.tex:5910-5911`, actual ceiling `30`) are logged in
`README.md`. Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1803_05252

universe u v w

/-! ## Section 1: Toy 2x2 Vertical-Bar Embedding and Models (`main.tex` Sections 2--3) -/

/-- The 9 constants of the $2 \times 2$ vertical-bar toy problem (`main.tex:207-280`): target class
constant `v`, black pixel constants `c₁..c₄`, and white pixel constants `c₅..c₈`. -/
inductive ToyConst : Type where
  /-- Target vertical-bar class constant $v$. -/
  | v
  /-- Bottom-left black pixel $c_1 = c_{21\mathbf{b}}$. -/
  | c₁
  /-- Top-left black pixel $c_2 = c_{11\mathbf{b}}$. -/
  | c₂
  /-- Top-right black pixel $c_3 = c_{12\mathbf{b}}$. -/
  | c₃
  /-- Bottom-right black pixel $c_4 = c_{22\mathbf{b}}$. -/
  | c₄
  /-- Bottom-left white pixel $c_5$. -/
  | c₅
  /-- Top-left white pixel $c_6$. -/
  | c₆
  /-- Top-right white pixel $c_7$. -/
  | c₇
  /-- Bottom-right white pixel $c_8$. -/
  | c₈
  deriving DecidableEq

instance : Fintype ToyConst :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i ↦ match i with
        | 0 => .v | 1 => .c₁ | 2 => .c₂ | 3 => .c₃ | 4 => .c₄
        | 5 => .c₅ | 6 => .c₆ | 7 => .c₇ | 8 => .c₈
      invFun := fun
        | .v => 0 | .c₁ => 1 | .c₂ => 2 | .c₃ => 3 | .c₄ => 4
        | .c₅ => 5 | .c₆ => 6 | .c₇ => 7 | .c₈ => 8
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

/-- First positive training image $T_1^+ = c_1 \odot c_2 \odot c_7 \odot c_8$ (left vertical bar,
`main.tex:143, 283-352`). -/
def toyT1Pos : FreeSemilatSup ToyConst :=
  FreeSemilatSup.singleton .c₁ ⊔ .singleton .c₂ ⊔ .singleton .c₇ ⊔ .singleton .c₈

/-- Second positive training image $T_2^+ = c_3 \odot c_4 \odot c_5 \odot c_6$ (right vertical bar,
`main.tex:155, 4692-4695`). -/
def toyT2Pos : FreeSemilatSup ToyConst :=
  FreeSemilatSup.singleton .c₃ ⊔ .singleton .c₄ ⊔ .singleton .c₅ ⊔ .singleton .c₆

/-- First negative training image $T_1^- = c_2 \odot c_4 \odot c_5 \odot c_7$ (main diagonal,
`main.tex:170-171, 4697-4700`). -/
def toyT1Neg : FreeSemilatSup ToyConst :=
  FreeSemilatSup.singleton .c₂ ⊔ .singleton .c₄ ⊔ .singleton .c₅ ⊔ .singleton .c₇

/-- Second negative training image $T_2^- = c_3 \odot c_5 \odot c_6 \odot c_8$ (top-right black
only, `main.tex:182, 4702-4705`). -/
def toyT2Neg : FreeSemilatSup ToyConst :=
  FreeSemilatSup.singleton .c₃ ⊔ .singleton .c₅ ⊔ .singleton .c₆ ⊔ .singleton .c₈

/-- Third negative training image $T_3^- = c_4 \odot c_5 \odot c_6 \odot c_7$ (bottom-right black
only, `main.tex:193, 4707-4710`). -/
def toyT3Neg : FreeSemilatSup ToyConst :=
  FreeSemilatSup.singleton .c₄ ⊔ .singleton .c₅ ⊔ .singleton .c₆ ⊔ .singleton .c₇

/-- Training relation set $R$ for the $2 \times 2$ toy vertical-bar problem
(`main.tex:131-197, 358`): two positive relations `v < T₁⁺, T₂⁺` and three negative relations
`v ≰ T₁⁻, T₂⁻, T₃⁻`. -/
def toyRelSet : RelSet ToyConst where
  pos := {(.singleton .v, toyT1Pos), (.singleton .v, toyT2Pos)}
  neg := {(.singleton .v, toyT1Neg), (.singleton .v, toyT2Neg), (.singleton .v, toyT3Neg)}

lemma toyRelSet_pos_def :
    toyRelSet.pos = {(.singleton .v, toyT1Pos), (.singleton .v, toyT2Pos)} := by
  unfold toyRelSet; rfl

lemma toyRelSet_neg_def :
    toyRelSet.neg =
      {(.singleton .v, toyT1Neg), (.singleton .v, toyT2Neg), (.singleton .v, toyT3Neg)} := by
  unfold toyRelSet; rfl

/-- Constant assigned to pixel `(i, j)` (`i = 0` top, `i = 1` bottom; `j = 0` left, `j = 1` right)
with black (`true`) or white (`false`) color (`main.tex:207-280, 5745`). -/
def toyPixelConst (p : Fin 2 × Fin 2) (isBlack : Bool) : ToyConst :=
  match p.1, p.2, isBlack with
  | 1, 0, true => .c₁ | 0, 0, true => .c₂ | 0, 1, true => .c₃ | 1, 1, true => .c₄
  | 1, 0, false => .c₅ | 0, 0, false => .c₆ | 0, 1, false => .c₇ | 1, 1, false => .c₈

/-- Term encoding a $2 \times 2$ Boolean image `img : Fin 2 × Fin 2 → Bool` as the merge of its 4
pixel constants. -/
def toyImageTerm (img : Fin 2 × Fin 2 → Bool) : FreeSemilatSup ToyConst :=
  FreeSemilatSup.ofFinset (Finset.univ.image fun p : Fin 2 × Fin 2 ↦ toyPixelConst p (img p))

@[simp]
lemma mem_toyImageTerm_iff {img : Fin 2 × Fin 2 → Bool} {c : ToyConst} :
    c ∈ toyImageTerm img ↔ ∃ p : Fin 2 × Fin 2, toyPixelConst p (img p) = c := by
  simp [toyImageTerm]

/-- Every positive and negative training term matches its $2 \times 2$ bitmap under
`toyImageTerm`. -/
theorem toyTraining_eq_toyImageTerm :
    toyT1Pos = toyImageTerm (fun p ↦ decide (p.2 = 0)) ∧
    toyT2Pos = toyImageTerm (fun p ↦ decide (p.2 = 1)) ∧
    toyT1Neg = toyImageTerm (fun p ↦ decide (p = (0, 0) ∨ p = (1, 1))) ∧
    toyT2Neg = toyImageTerm (fun p ↦ decide (p = (0, 1))) ∧
    toyT3Neg = toyImageTerm (fun p ↦ decide (p = (1, 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext c
    simp only [FreeSemilatSup.mem_toSet, toyT1Pos, toyT2Pos, toyT1Neg, toyT2Neg, toyT3Neg,
      FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton, mem_toyImageTerm_iff]
    cases c <;> simp [toyPixelConst, Prod.exists, Fin.exists_fin_two]

/-! ### Step-by-step Sparse Crossing 2-atom (+ 0) model, trace reduction, and pinning -/

/-- Atoms of the post-Sparse-Crossing $2 \times 2$ model (`main.tex:4533`): `zero`, `phi2`, `phi3`.
-/
inductive ToySparseAtom : Type where
  /-- Universal baseline atom `0` contained in every constant. -/
  | zero
  /-- Atom `φ₂` shared by `v`, `c₁`, and `c₃`. -/
  | phi2
  /-- Atom `φ₃` shared by `v`, `c₁`, and `c₄`. -/
  | phi3
  deriving DecidableEq

/-- Atomized model obtained after Sparse Crossing on the $2 \times 2$ training set
(`main.tex:4533`). -/
def toySparseModel : AtomizedModel ToyConst ToySparseAtom where
  constAtoms c := match c with
    | .v => Set.univ
    | .c₁ => Set.univ
    | .c₃ => {.zero, .phi2}
    | .c₄ => {.zero, .phi3}
    | _ => {.zero}

@[simp]
lemma mem_toySparseModel_constAtoms (c : ToyConst) (φ : ToySparseAtom) :
    φ ∈ toySparseModel.constAtoms c ↔
      match φ with
      | .zero => True
      | .phi2 => c = .v ∨ c = .c₁ ∨ c = .c₃
      | .phi3 => c = .v ∨ c = .c₁ ∨ c = .c₄ := by
  cases c <;> cases φ <;> simp [toySparseModel]

/-- `toySparseModel` satisfies all five training relations in `toyRelSet` and reproduces the exact
atom lower segments listed at `main.tex:4533`. -/
theorem toySparseModel_models :
    toySparseModel.Models toyRelSet ∧
    toySparseModel.termAtoms (.singleton .v) = Set.univ ∧
    toySparseModel.termAtoms toyT1Pos = Set.univ ∧
    toySparseModel.termAtoms toyT2Pos = Set.univ ∧
    toySparseModel.termAtoms toyT1Neg = {.zero, .phi3} ∧
    toySparseModel.termAtoms toyT2Neg = {.zero, .phi2} ∧
    toySparseModel.termAtoms toyT3Neg = {.zero, .phi3} := by
  have hv : toySparseModel.termAtoms (.singleton .v) = Set.univ := by
    ext φ; cases φ <;> simp
  have ht1p : toySparseModel.termAtoms toyT1Pos = Set.univ := by
    ext φ
    simp only [AtomizedModel.mem_termAtoms, toyT1Pos, FreeSemilatSup.mem_sup,
      FreeSemilatSup.mem_singleton, mem_toySparseModel_constAtoms, Set.mem_univ, iff_true]
    cases φ <;> [exact ⟨.c₁, Or.inl (Or.inl (Or.inl rfl)), trivial⟩;
      exact ⟨.c₁, Or.inl (Or.inl (Or.inl rfl)), Or.inr (Or.inl rfl)⟩;
      exact ⟨.c₁, Or.inl (Or.inl (Or.inl rfl)), Or.inr (Or.inl rfl)⟩]
  have ht2p : toySparseModel.termAtoms toyT2Pos = Set.univ := by
    ext φ
    simp only [AtomizedModel.mem_termAtoms, toyT2Pos, FreeSemilatSup.mem_sup,
      FreeSemilatSup.mem_singleton, mem_toySparseModel_constAtoms, Set.mem_univ, iff_true]
    cases φ <;> [exact ⟨.c₃, Or.inl (Or.inl (Or.inl rfl)), trivial⟩;
      exact ⟨.c₃, Or.inl (Or.inl (Or.inl rfl)), Or.inr (Or.inr rfl)⟩;
      exact ⟨.c₄, Or.inl (Or.inl (Or.inr rfl)), Or.inr (Or.inr rfl)⟩]
  have ht1n : toySparseModel.termAtoms toyT1Neg = {.zero, .phi3} := by
    ext φ
    simp only [AtomizedModel.mem_termAtoms, toyT1Neg, FreeSemilatSup.mem_sup,
      FreeSemilatSup.mem_singleton, mem_toySparseModel_constAtoms, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases φ <;> simp
  have ht2n : toySparseModel.termAtoms toyT2Neg = {.zero, .phi2} := by
    ext φ
    simp only [AtomizedModel.mem_termAtoms, toyT2Neg, FreeSemilatSup.mem_sup,
      FreeSemilatSup.mem_singleton, mem_toySparseModel_constAtoms, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases φ <;> simp
  have ht3n : toySparseModel.termAtoms toyT3Neg = {.zero, .phi3} := by
    ext φ
    simp only [AtomizedModel.mem_termAtoms, toyT3Neg, FreeSemilatSup.mem_sup,
      FreeSemilatSup.mem_singleton, mem_toySparseModel_constAtoms, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases φ <;> simp
  refine ⟨?_, hv, ht1p, ht2p, ht1n, ht2n, ht3n⟩
  rw [AtomizedModel.models_iff, toyRelSet_pos_def, toyRelSet_neg_def]
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl) <;> rw [AtomizedModel.modelLe_iff, hv] <;> [rw [ht1p]; rw [ht2p]]
  · rintro r (rfl | rfl | rfl) hle <;> rw [AtomizedModel.modelLe_iff, hv] at hle
    · have : ToySparseAtom.phi2 ∈ toySparseModel.termAtoms toyT1Neg := hle (Set.mem_univ _)
      rw [ht1n] at this; rcases this with h | h <;> cases h
    · have : ToySparseAtom.phi3 ∈ toySparseModel.termAtoms toyT2Neg := hle (Set.mem_univ _)
      rw [ht2n] at this; rcases this with h | h <;> cases h
    · have : ToySparseAtom.phi2 ∈ toySparseModel.termAtoms toyT3Neg := hle (Set.mem_univ _)
      rw [ht3n] at this; rcases this with h | h <;> cases h

/-- Atoms of the trace-reduction example adding `β → c₁` (`main.tex:4545`). -/
inductive ToySparsePlusBetaAtom : Type where
  /-- Universal baseline atom `0`. -/
  | zero
  /-- Atom `φ₂`. -/
  | phi2
  /-- Atom `φ₃`. -/
  | phi3
  /-- Extra atom `β` edged solely to `c₁`. -/
  | beta
  deriving DecidableEq

/-- Dual atoms `{0*, ζ₁, ζ₂, ζ₃}` of the traced $2 \times 2$ system (`main.tex:5006-5018, 5125`).
-/
inductive ToyDualAtom : Type where
  /-- Universal dual atom `0*`. -/
  | zeroStar
  /-- Dual atom `ζ₁` separating `T₁⁻`. -/
  | zeta1
  /-- Dual atom `ζ₂` separating `T₂⁻`. -/
  | zeta2
  /-- Dual atom `ζ₃` separating `T₃⁻`. -/
  | zeta3
  deriving DecidableEq

/-- Atomized model with extra atom `β` placed below `c₁` (`main.tex:4545`). -/
def toySparsePlusBetaModel : AtomizedModel ToyConst ToySparsePlusBetaAtom where
  constAtoms c := match c with
    | .v => {.zero, .phi2, .phi3}
    | .c₁ => Set.univ
    | .c₃ => {.zero, .phi2}
    | .c₄ => {.zero, .phi3}
    | _ => {.zero}

@[simp]
lemma mem_toySparsePlusBetaModel_constAtoms (c : ToyConst) (φ : ToySparsePlusBetaAtom) :
    φ ∈ toySparsePlusBetaModel.constAtoms c ↔
      match φ with
      | .zero => True
      | .phi2 => c = .v ∨ c = .c₁ ∨ c = .c₃
      | .phi3 => c = .v ∨ c = .c₁ ∨ c = .c₄
      | .beta => c = .c₁ := by
  cases c <;> cases φ <;> simp [toySparsePlusBetaModel]

private def toyDualAtomMem (φ : ToySparsePlusBetaAtom) (ζ : ToyDualAtom) : Prop :=
  match φ, ζ with
  | .zero, _ => True
  | .phi2, .zeroStar | .phi2, .zeta2 => True
  | .phi3, .zeroStar | .phi3, .zeta1 | .phi3, .zeta3 => True
  | .beta, .zeroStar => True
  | _, _ => False

private def toyPlusBetaReach :
    MasterVertex ToyConst ToySparsePlusBetaAtom →
    MasterVertex ToyConst ToySparsePlusBetaAtom → Prop
  | .term s, .term t => s ≤ t
  | .atom φ, .term t => φ ∈ toySparsePlusBetaModel.termAtoms t
  | .atom φ, .atom ψ => φ = ψ
  | .term _, .atom _ => False

private def toyPlusBetaDualAdj :
    DualVertex ToyConst ToySparsePlusBetaAtom ToyDualAtom →
    DualVertex ToyConst ToySparsePlusBetaAtom ToyDualAtom → Prop
  | .atom ζ, .dual (.atom φ) => toyDualAtomMem φ ζ
  | .atom ζ, .dual (.term t) => ∀ c ∈ t, ∀ φ ∈ toySparsePlusBetaModel.constAtoms c,
      toyDualAtomMem φ ζ
  | .dual y, .dual x => toyPlusBetaReach x y
  | _, _ => False

/-- Graph and dual-graph system for the $2 \times 2$ traced model with extra atom `β`
(`main.tex:4545-5127`). -/
def toySparsePlusBetaSystem :
    AlgebraGraphSystem ToyConst ToySparsePlusBetaAtom ToyDualAtom where
  masterGraph := { Adj := toyPlusBetaReach }
  dualGraph := { Adj := toyPlusBetaDualAdj }

private lemma toyPlusBetaReach_trans {x y z : MasterVertex ToyConst ToySparsePlusBetaAtom}
    (h1 : toyPlusBetaReach x y) (h2 : toyPlusBetaReach y z) : toyPlusBetaReach x z := by
  cases x <;> cases y <;> cases z <;> simp only [toyPlusBetaReach] at h1 h2 ⊢
  · exact le_trans h1 h2
  · rcases (AtomizedModel.mem_termAtoms _).mp h1 with ⟨c, hc, hφ⟩
    exact (AtomizedModel.mem_termAtoms _).mpr ⟨c, h2 hc, hφ⟩
  · subst h1; exact h2
  · subst h1; exact h2

private lemma toySparsePlusBetaSystem_mReach_iff
    (x y : MasterVertex ToyConst ToySparsePlusBetaAtom) :
    toySparsePlusBetaSystem.mReach x y ↔ toyPlusBetaReach x y := by
  rw [AlgebraGraphSystem.mReach_def]
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  induction h with
  | refl => cases x <;> simp [toyPlusBetaReach]
  | tail _ hstep ih => exact toyPlusBetaReach_trans ih hstep

private lemma toyPlusBetaDualAdj_trans
    {u v w : DualVertex ToyConst ToySparsePlusBetaAtom ToyDualAtom}
    (h1 : toyPlusBetaDualAdj u v) (h2 : toyPlusBetaDualAdj v w) :
    toyPlusBetaDualAdj u w := by
  cases u with
  | dual x => cases v with
    | atom _ => exact False.elim h1
    | dual y => cases w with
      | atom _ => exact False.elim h2
      | dual z => exact toyPlusBetaReach_trans h2 h1
  | atom ζ => cases v with
    | atom _ => exact False.elim h1
    | dual y => cases w with
      | atom _ => exact False.elim h2
      | dual z =>
        cases y with
        | term s =>
          cases z with
          | atom φ =>
            rcases (AtomizedModel.mem_termAtoms _).mp h2 with ⟨c, hc, hφ⟩
            exact h1 c hc φ hφ
          | term t =>
            intro c hc φ hφ
            exact h1 c (h2 hc) φ hφ
        | atom ψ =>
          cases z with
          | atom φ =>
            simp only [toyPlusBetaDualAdj, toyPlusBetaReach] at h1 h2 ⊢
            subst h2; exact h1
          | term _ => exact False.elim h2

private lemma toySparsePlusBetaSystem_dReach_atom_iff (ζ : ToyDualAtom)
    (v : DualVertex ToyConst ToySparsePlusBetaAtom ToyDualAtom) :
    toySparsePlusBetaSystem.dReach (.atom ζ) v ↔
      v = .atom ζ ∨ toyPlusBetaDualAdj (.atom ζ) v := by
  rw [AlgebraGraphSystem.dReach_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ .refl) (fun hadj ↦ .single hadj)⟩
  induction h with
  | refl => exact Or.inl rfl
  | @tail mid w _ hstep ih =>
    rcases ih with rfl | ih
    · exact Or.inr hstep
    · exact Or.inr (toyPlusBetaDualAdj_trans ih hstep)

/-- `toySparsePlusBetaSystem` satisfies `AlgebraGraphSystem.IsValid`. -/
theorem toySparsePlusBetaSystem_isValid : toySparsePlusBetaSystem.IsValid where
  const_to_term c t hct := by
    rw [MasterVertex.const_def, toySparsePlusBetaSystem_mReach_iff]
    exact (FreeSemilatSup.singleton_le_iff).mpr hct
  atom_to_term_iff φ t := by
    simp only [toySparsePlusBetaSystem_mReach_iff, MasterVertex.const_def, toyPlusBetaReach,
      AtomizedModel.termAtoms_singleton, AtomizedModel.mem_termAtoms]
  reverse_edge x y hxy := by
    rw [AlgebraGraphSystem.dReach_def]
    exact .single hxy

/-- Exact trace identities for `toySparsePlusBetaSystem` (`main.tex:5125-5127`):
`Tr(0) = {0*, ζ₁, ζ₂, ζ₃}`, `Tr(φ₂) = {0*, ζ₂}`, `Tr(φ₃) = {0*, ζ₁, ζ₃}`, `Tr(β) = {0*}`,
and `Tr(c₁) = {0*}`. -/
theorem toySparsePlusBetaSystem_traces :
    toySparsePlusBetaSystem.trace (.atom .zero) = Set.univ ∧
    toySparsePlusBetaSystem.trace (.atom .phi2) = {.zeroStar, .zeta2} ∧
    toySparsePlusBetaSystem.trace (.atom .phi3) = {.zeroStar, .zeta1, .zeta3} ∧
    toySparsePlusBetaSystem.trace (.atom .beta) = {.zeroStar} ∧
    toySparsePlusBetaSystem.trace (.const .c₁) = {.zeroStar} := by
  have hatom : ∀ φ : ToySparsePlusBetaAtom,
      toySparsePlusBetaSystem.trace (.atom φ) = {ζ | toyDualAtomMem φ ζ} := fun φ ↦ by
    ext ζ
    simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
      AlgebraGraphSystem.mem_dualGLa, toySparsePlusBetaSystem_mReach_iff,
      toySparsePlusBetaSystem_dReach_atom_iff, toyPlusBetaReach, toyPlusBetaDualAdj,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases h φ rfl with hbad | hm
      · cases hbad
      · exact hm
    · intro h ψ hψ
      subst hψ
      exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hatom .zero]; ext ζ; cases ζ <;> simp [toyDualAtomMem]
  · rw [hatom .phi2]; ext ζ; cases ζ <;> simp [toyDualAtomMem]
  · rw [hatom .phi3]; ext ζ; cases ζ <;> simp [toyDualAtomMem]
  · rw [hatom .beta]; ext ζ; cases ζ <;> simp [toyDualAtomMem]
  · ext ζ
    simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
      AlgebraGraphSystem.mem_dualGLa, MasterVertex.const_def, toySparsePlusBetaSystem_mReach_iff,
      toySparsePlusBetaSystem_dReach_atom_iff, toyPlusBetaReach, AtomizedModel.termAtoms_singleton,
      mem_toySparsePlusBetaModel_constAtoms, toyPlusBetaDualAdj, Set.mem_singleton_iff]
    cases ζ with
    | zeroStar =>
      refine ⟨fun _ ↦ rfl, fun _ φ _ ↦ Or.inr (by cases φ <;> simp [toyDualAtomMem])⟩
    | _ =>
      refine ⟨fun h ↦ ?_, fun hbad ↦ by cases hbad⟩
      rcases h .beta trivial with hbad | hm
      · cases hbad
      · exact False.elim hm

/-- Trace-invariant reduction (`main.tex:4540-5128`): restricting `toySparsePlusBetaSystem` to
`Q = {zero, phi2, phi3}` preserves the trace of every constant and term and hence all trace
constraints, while `toySparsePlusBetaModel.removeAtom .beta` matches `toySparseModel` on all
order relations. -/
theorem toySparsePlusBeta_traceReduction :
    let Q : Set ToySparsePlusBetaAtom := {.zero, .phi2, .phi3}
    (∀ c : ToyConst,
      subModelTrace toySparsePlusBetaSystem Q (.const c) =
        toySparsePlusBetaSystem.trace (.const c)) ∧
    (∀ t : FreeSemilatSup ToyConst,
      (restrictMasterAtoms toySparsePlusBetaSystem Q).trace (.term t) =
        toySparsePlusBetaSystem.trace (.term t)) ∧
    ((restrictMasterAtoms toySparsePlusBetaSystem Q).HasTraceConstraints toyRelSet ↔
      toySparsePlusBetaSystem.HasTraceConstraints toyRelSet) ∧
    (∀ a b : FreeSemilatSup ToyConst,
      (toySparsePlusBetaModel.removeAtom .beta).modelLe a b ↔ toySparseModel.modelLe a b) := by
  intro Q
  have hconst : ∀ c : ToyConst,
      subModelTrace toySparsePlusBetaSystem Q (.const c) =
        toySparsePlusBetaSystem.trace (.const c) := by
    intro c
    ext ζ
    simp only [subModelTrace_def, AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
      AlgebraGraphSystem.mem_dualGLa, MasterVertex.const_def, toySparsePlusBetaSystem_mReach_iff,
      toySparsePlusBetaSystem_dReach_atom_iff, toyPlusBetaReach, AtomizedModel.termAtoms_singleton,
      mem_toySparsePlusBetaModel_constAtoms, Set.mem_iInter₂, Set.mem_inter_iff]
    constructor
    · intro h φ hφ
      cases φ with
      | zero => exact h .zero ⟨hφ, Or.inl rfl⟩
      | phi2 => exact h .phi2 ⟨hφ, Or.inr (Or.inl rfl)⟩
      | phi3 => exact h .phi3 ⟨hφ, Or.inr (Or.inr rfl)⟩
      | beta =>
        have hc1 : c = .c₁ := hφ
        subst hc1
        rcases h .phi2 ⟨by simp, Or.inr (Or.inl rfl)⟩ with hbad | h2
        · cases hbad
        · rcases h .phi3 ⟨by simp, Or.inr (Or.inr rfl)⟩ with hbad | h3
          · cases hbad
          · cases ζ with
            | zeroStar => exact Or.inr trivial
            | zeta1 | zeta3 => exact False.elim h2
            | zeta2 => exact False.elim h3
    · intro h φ hφ
      exact h φ hφ.1
  refine ⟨hconst,
    restrictMasterAtoms_preserves_trace_of_const toySparsePlusBetaSystem_isValid hconst,
    restrictMasterAtoms_preserves_traceConstraints toySparsePlusBetaSystem_isValid hconst
      toyRelSet,
    fun a b ↦ ?_⟩
  let toPlus : ToySparseAtom → ToySparsePlusBetaAtom
    | .zero => .zero | .phi2 => .phi2 | .phi3 => .phi3
  have hmem : ∀ (t : FreeSemilatSup ToyConst) (φ : ToySparsePlusBetaAtom),
      φ ∈ (toySparsePlusBetaModel.removeAtom .beta).termAtoms t ↔
        ∃ ψ : ToySparseAtom, toPlus ψ = φ ∧ ψ ∈ toySparseModel.termAtoms t := by
    intro t φ
    simp only [AtomizedModel.removeAtom_termAtoms, AtomizedModel.mem_termAtoms, Set.mem_sdiff,
      Set.mem_singleton_iff, mem_toySparsePlusBetaModel_constAtoms, mem_toySparseModel_constAtoms]
    constructor
    · rintro ⟨⟨c, hct, hφc⟩, hne⟩
      cases φ with
      | zero => exact ⟨.zero, rfl, c, hct, trivial⟩
      | phi2 => exact ⟨.phi2, rfl, c, hct, hφc⟩
      | phi3 => exact ⟨.phi3, rfl, c, hct, hφc⟩
      | beta => exact absurd rfl hne
    · rintro ⟨ψ, hψ, c, hct, hψc⟩
      cases ψ <;> subst hψ <;> exact ⟨⟨c, hct, hψc⟩, by decide⟩
  simp only [AtomizedModel.modelLe_iff]
  constructor
  · intro h φ hφ
    rcases (hmem b (toPlus φ)).mp (h ((hmem a (toPlus φ)).mpr ⟨φ, rfl, hφ⟩)) with
      ⟨ψ, hψ, hψb⟩
    cases φ <;> cases ψ <;> simp [toPlus] at hψ <;> exact hψb
  · intro h φ hφ
    rcases (hmem a φ).mp hφ with ⟨ψ, rfl, hψa⟩
    exact (hmem b _).mpr ⟨ψ, rfl, h hψa⟩

/-- Explicit pinning terms for `φ₂` and `φ₃` in `toySparseModel` (`main.tex:5141-5143`),
resolving the `main.tex:5141` index swap (`φ₂ < c₄` printed for `φ₃ < c₄`). -/
theorem toySparseModel_pinningTerms :
    pinningTerm toySparseModel .phi2 =
      FreeSemilatSup.singleton .c₂ ⊔ .singleton .c₄ ⊔ .singleton .c₅ ⊔
        .singleton .c₆ ⊔ .singleton .c₇ ⊔ .singleton .c₈ ∧
    pinningTerm toySparseModel .phi3 =
      FreeSemilatSup.singleton .c₂ ⊔ .singleton .c₃ ⊔ .singleton .c₅ ⊔
        .singleton .c₆ ⊔ .singleton .c₇ ⊔ .singleton .c₈ ∧
    toySparseModel.Models (pinningRelSet toySparseModel Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext c
    simp only [FreeSemilatSup.mem_toSet, mem_pinningTerm_iff, mem_toySparseModel_constAtoms,
      FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton]
    cases c <;> simp
  · ext c
    simp only [FreeSemilatSup.mem_toSet, mem_pinningTerm_iff, mem_toySparseModel_constAtoms,
      FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton]
    cases c <;> simp
  · rw [AtomizedModel.models_iff, pinningRelSet_pos]
    refine ⟨fun _ h ↦ False.elim h, ?_⟩
    rintro r hr hle
    rw [mem_pinningRelSet_neg] at hr
    rcases hr with ⟨φ, _, c, hφc, rfl⟩
    rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton] at hle
    exact not_mem_termAtoms_pinningTerm toySparseModel φ (hle hφc)

/-! ### Exact 4-atom, 16-atom freest, and 3-atom least-free 2x2 models -/

/-- Exact 4-atom class solution for the $2 \times 2$ vertical-bar problem (Section 3.1,
Eq. (16), `main.tex:5699-5769`), with atoms indexed by pairs
`(i₀, i₁) : Fin 2 × Fin 2` selecting one row in column 0 and one row in column 1. -/
def toyFourAtomModel : AtomizedModel ToyConst (Fin 2 × Fin 2) where
  constAtoms c := match c with
    | .v => Set.univ
    | .c₁ => {a | a.1 = 1}
    | .c₂ => {a | a.1 = 0}
    | .c₃ => {a | a.2 = 0}
    | .c₄ => {a | a.2 = 1}
    | _ => ∅

@[simp]
lemma mem_toyFourAtomModel_constAtoms (c : ToyConst) (a : Fin 2 × Fin 2) :
    a ∈ toyFourAtomModel.constAtoms c ↔
      match c with
      | .v => True
      | .c₁ => a.1 = 1
      | .c₂ => a.1 = 0
      | .c₃ => a.2 = 0
      | .c₄ => a.2 = 1
      | _ => False := by
  cases c <;> simp [toyFourAtomModel]

/-- `toyFourAtomModel` models the training set `toyRelSet`. -/
theorem toyFourAtomModel_models : toyFourAtomModel.Models toyRelSet := by
  rw [AtomizedModel.models_iff, toyRelSet_pos_def, toyRelSet_neg_def]
  have hv : ∀ a : Fin 2 × Fin 2, a ∈ toyFourAtomModel.termAtoms (.singleton .v) := by
    intro a; simp
  refine ⟨?_, ?_⟩
  · rintro r (rfl | rfl) <;> rw [AtomizedModel.modelLe_iff] <;> rintro ⟨a₁, a₂⟩ _ <;>
      rw [AtomizedModel.mem_termAtoms]
    · fin_cases a₁
      · exact ⟨.c₂, by simp [toyT1Pos], by simp⟩
      · exact ⟨.c₁, by simp [toyT1Pos], by simp⟩
    · fin_cases a₂
      · exact ⟨.c₃, by simp [toyT2Pos], by simp⟩
      · exact ⟨.c₄, by simp [toyT2Pos], by simp⟩
  · rintro r (rfl | rfl | rfl) hle <;> rw [AtomizedModel.modelLe_iff] at hle
    · have ha : (1, 0) ∈ toyFourAtomModel.termAtoms toyT1Neg := hle (hv (1, 0))
      rw [AtomizedModel.mem_termAtoms] at ha
      rcases ha with ⟨c, hc, hca⟩
      simp only [toyT1Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hca
    · have ha : (1, 1) ∈ toyFourAtomModel.termAtoms toyT2Neg := hle (hv (1, 1))
      rw [AtomizedModel.mem_termAtoms] at ha
      rcases ha with ⟨c, hc, hca⟩
      simp only [toyT2Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hca
    · have ha : (0, 0) ∈ toyFourAtomModel.termAtoms toyT3Neg := hle (hv (0, 0))
      rw [AtomizedModel.mem_termAtoms] at ha
      rcases ha with ⟨c, hc, hca⟩
      simp only [toyT3Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hca

private lemma toyPixelConst_mem_fourAtom (p : Fin 2 × Fin 2) (b : Bool) (a : Fin 2 × Fin 2)
    (hca : a ∈ toyFourAtomModel.constAtoms (toyPixelConst p b)) :
    b = true ∧ ((p.2 = 0 ∧ a.1 = p.1) ∨ (p.2 = 1 ∧ a.2 = p.1)) := by
  rcases p with ⟨r, col⟩
  fin_cases r <;> fin_cases col <;>
  · cases b
    · simp [toyPixelConst] at hca
    · simp only [toyPixelConst, mem_toyFourAtomModel_constAtoms] at hca
      simp [hca]

/-- Exact classification theorem for all $16$ $2 \times 2$ images (`eq:solution_bar` $\iff$
`eq:imagewithline_small`, `main.tex:5745-5769`): `toyFourAtomModel` models `v ≤ I` iff `img`
contains an all-black vertical bar in column 0 or column 1. -/
theorem toyFourAtomModel_classifies_image (img : Fin 2 × Fin 2 → Bool) :
    toyFourAtomModel.modelLe (.singleton .v) (toyImageTerm img) ↔
      ∃ j : Fin 2, ∀ i : Fin 2, img (i, j) = true := by
  rw [AtomizedModel.modelLe_iff]
  have hmem : ∀ (a : Fin 2 × Fin 2),
      a ∈ toyFourAtomModel.termAtoms (toyImageTerm img) ↔
        img (a.1, 0) = true ∨ img (a.2, 1) = true := by
    intro a
    rw [AtomizedModel.mem_termAtoms]
    constructor
    · rintro ⟨c, hc, hca⟩
      rw [mem_toyImageTerm_iff] at hc
      rcases hc with ⟨p, rfl⟩
      rcases toyPixelConst_mem_fourAtom p (img p) a hca with
        ⟨hb, ⟨hcol, ha⟩ | ⟨hcol, ha⟩⟩
      · have hp : p = (a.1, 0) := Prod.ext ha.symm hcol
        left; rw [← hp, hb]
      · have hp : p = (a.2, 1) := Prod.ext ha.symm hcol
        right; rw [← hp, hb]
    · rintro (h0 | h1)
      · rcases a with ⟨a₁, a₂⟩
        fin_cases a₁
        · change img (0, 0) = true at h0
          exact ⟨.c₂, mem_toyImageTerm_iff.mpr ⟨(0, 0), by simp [toyPixelConst, h0]⟩, by simp⟩
        · change img (1, 0) = true at h0
          exact ⟨.c₁, mem_toyImageTerm_iff.mpr ⟨(1, 0), by simp [toyPixelConst, h0]⟩, by simp⟩
      · rcases a with ⟨a₁, a₂⟩
        fin_cases a₂
        · change img (0, 1) = true at h1
          exact ⟨.c₃, mem_toyImageTerm_iff.mpr ⟨(0, 1), by simp [toyPixelConst, h1]⟩, by simp⟩
        · change img (1, 1) = true at h1
          exact ⟨.c₄, mem_toyImageTerm_iff.mpr ⟨(1, 1), by simp [toyPixelConst, h1]⟩, by simp⟩
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot 0
    obtain ⟨i₁, hi₁⟩ := hnot 1
    have hbad := (hmem (i₀, i₁)).mp (h (by simp))
    exact hbad.elim (fun heq ↦ absurd heq hi₀) (fun heq ↦ absurd heq hi₁)
  · rintro ⟨j, hj⟩ a _
    rw [hmem]
    fin_cases j
    · exact Or.inl (hj a.1)
    · exact Or.inr (hj a.2)

/-- Enumeration of the four constants appearing in positive training term `toyT1Pos`. -/
def toyT1Const : Fin 4 → ToyConst
  | 0 => .c₁ | 1 => .c₂ | 2 => .c₇ | 3 => .c₈

/-- Enumeration of the four constants appearing in positive training term `toyT2Pos`. -/
def toyT2Const : Fin 4 → ToyConst
  | 0 => .c₃ | 1 => .c₄ | 2 => .c₅ | 3 => .c₆

/-- The 16-atom freest model of the $2 \times 2$ toy problem (`fig:atomsFreest`,
`main.tex:5977-6181`), with atoms indexed by pairs `(k, l) : Fin 4 × Fin 4` selecting one constant
from `T₁⁺` and one constant from `T₂⁺`. -/
def toyFreest16Model : AtomizedModel ToyConst (Fin 4 × Fin 4) where
  constAtoms c := {p | c = .v ∨ c = toyT1Const p.1 ∨ c = toyT2Const p.2}

@[simp]
lemma mem_toyFreest16Model_constAtoms (c : ToyConst) (p : Fin 4 × Fin 4) :
    p ∈ toyFreest16Model.constAtoms c ↔ c = .v ∨ c = toyT1Const p.1 ∨ c = toyT2Const p.2 :=
  Iff.rfl

/-- The 3-atom least-free model of the $2 \times 2$ toy problem (`fig:atomsLeastFree`,
`main.tex:6186-6228`), whose 3 atoms are the constant complements of `T₁⁻`, `T₂⁻`, and `T₃⁻`. -/
def toyLeastFreeModel : AtomizedModel ToyConst (Fin 3) where
  constAtoms c := match c with
    | .v => Set.univ
    | .c₁ => Set.univ
    | .c₂ => {1, 2}
    | .c₃ => {0, 2}
    | .c₄ => {1}
    | .c₅ => ∅
    | .c₆ => {0}
    | .c₇ => {1}
    | .c₈ => {0, 2}

@[simp]
lemma mem_toyLeastFreeModel_constAtoms (c : ToyConst) (k : Fin 3) :
    k ∈ toyLeastFreeModel.constAtoms c ↔
      match c with
      | .v => True
      | .c₁ => True
      | .c₂ => k = 1 ∨ k = 2
      | .c₃ => k = 0 ∨ k = 2
      | .c₄ => k = 1
      | .c₅ => False
      | .c₆ => k = 0
      | .c₇ => k = 1
      | .c₈ => k = 0 ∨ k = 2 := by
  cases c <;> simp [toyLeastFreeModel]

/-- `toyFreest16Model` and `toyLeastFreeModel` both satisfy all five training relations in
`toyRelSet`. -/
theorem toyFreest16_and_leastFree_models :
    toyFreest16Model.Models toyRelSet ∧ toyLeastFreeModel.Models toyRelSet := by
  rw [AtomizedModel.models_iff, AtomizedModel.models_iff, toyRelSet_pos_def, toyRelSet_neg_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro r (rfl | rfl) <;> rw [AtomizedModel.modelLe_iff] <;> rintro ⟨p₁, p₂⟩ _ <;>
      rw [AtomizedModel.mem_termAtoms]
    · exact ⟨toyT1Const p₁, by fin_cases p₁ <;> simp [toyT1Const, toyT1Pos], by simp⟩
    · exact ⟨toyT2Const p₂, by fin_cases p₂ <;> simp [toyT2Const, toyT2Pos], by simp⟩
  · rintro r (rfl | rfl | rfl) hle <;> rw [AtomizedModel.modelLe_iff] at hle
    · have hp := hle (show (0, 0) ∈ toyFreest16Model.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hcp⟩
      simp only [toyT1Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp [toyT1Const, toyT2Const] at hcp
    · have hp := hle (show (0, 1) ∈ toyFreest16Model.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hcp⟩
      simp only [toyT2Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp [toyT1Const, toyT2Const] at hcp
    · have hp := hle (show (0, 0) ∈ toyFreest16Model.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hcp⟩
      simp only [toyT3Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp [toyT1Const, toyT2Const] at hcp
  · rintro r (rfl | rfl) <;> rw [AtomizedModel.modelLe_iff] <;> intro k _ <;>
      rw [AtomizedModel.mem_termAtoms]
    · exact ⟨.c₁, by simp [toyT1Pos], by simp⟩
    · fin_cases k
      · exact ⟨.c₃, by simp [toyT2Pos], by simp⟩
      · exact ⟨.c₄, by simp [toyT2Pos], by simp⟩
      · exact ⟨.c₃, by simp [toyT2Pos], by simp⟩
  · rintro r (rfl | rfl | rfl) hle <;> rw [AtomizedModel.modelLe_iff] at hle
    · have hp := hle (show (0 : Fin 3) ∈ toyLeastFreeModel.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hck⟩
      simp only [toyT1Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hck
    · have hp := hle (show (1 : Fin 3) ∈ toyLeastFreeModel.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hck⟩
      simp only [toyT2Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hck
    · have hp := hle (show (2 : Fin 3) ∈ toyLeastFreeModel.termAtoms (.singleton .v) by simp)
      rw [AtomizedModel.mem_termAtoms] at hp
      rcases hp with ⟨c, hc, hck⟩
      simp only [toyT3Neg, FreeSemilatSup.mem_sup, FreeSemilatSup.mem_singleton] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> simp at hck

private lemma freest16_const_imp {c : ToyConst} {b : FreeSemilatSup ToyConst}
    (hc : toyFreest16Model.constAtoms c ⊆ toyFreest16Model.termAtoms b) :
    .v ∈ b ∨ c ∈ b ∨ (∀ k : Fin 4, toyT1Const k ∈ b) ∨ (∀ l : Fin 4, toyT2Const l ∈ b) := by
  by_cases hvb : .v ∈ b
  · exact Or.inl hvb
  · by_cases hcb : c ∈ b
    · exact Or.inr (Or.inl hcb)
    · have ht12 : ∀ (k l : Fin 4),
          ((k, l) ∈ toyFreest16Model.constAtoms c) →
          toyT1Const k ∈ b ∨ toyT2Const l ∈ b := fun k l hkl ↦ by
        rcases (AtomizedModel.mem_termAtoms _).mp (hc hkl) with ⟨d, hdb, hd⟩
        rw [mem_toyFreest16Model_constAtoms] at hd
        rcases hd with rfl | rfl | rfl
        · exact absurd hdb hvb
        · exact Or.inl hdb
        · exact Or.inr hdb
      have elim_t1 : ∀ (k : Fin 4) (heq : toyT1Const k = c),
          ∀ l : Fin 4, toyT2Const l ∈ b := fun k heq l ↦ by
        rcases ht12 k l (Or.inr (Or.inl heq.symm)) with h1 | h2
        · exact absurd (heq ▸ h1) hcb
        · exact h2
      have elim_t2 : ∀ (l : Fin 4) (heq : toyT2Const l = c),
          ∀ k : Fin 4, toyT1Const k ∈ b := fun l heq k ↦ by
        rcases ht12 k l (Or.inr (Or.inr heq.symm)) with h1 | h2
        · exact h1
        · exact absurd (heq ▸ h2) hcb
      cases c with
      | v =>
        by_cases ht1 : ∀ k : Fin 4, toyT1Const k ∈ b
        · exact Or.inr (Or.inr (Or.inl ht1))
        · push Not at ht1
          rcases ht1 with ⟨k, hk⟩
          refine Or.inr (Or.inr (Or.inr fun l ↦ ?_))
          exact (ht12 k l (Or.inl rfl)).resolve_left hk
      | c₁ => exact Or.inr (Or.inr (Or.inr (elim_t1 0 rfl)))
      | c₂ => exact Or.inr (Or.inr (Or.inr (elim_t1 1 rfl)))
      | c₇ => exact Or.inr (Or.inr (Or.inr (elim_t1 2 rfl)))
      | c₈ => exact Or.inr (Or.inr (Or.inr (elim_t1 3 rfl)))
      | c₃ => exact Or.inr (Or.inr (Or.inl (elim_t2 0 rfl)))
      | c₄ => exact Or.inr (Or.inr (Or.inl (elim_t2 1 rfl)))
      | c₅ => exact Or.inr (Or.inr (Or.inl (elim_t2 2 rfl)))
      | c₆ => exact Or.inr (Or.inr (Or.inl (elim_t2 3 rfl)))

/-- `toyFreest16Model` (`fig:atomsFreest`) is strictly freer than `toyFourAtomModel`
(`picture:atoms22`), separating `c₅ ≤ c₁` (`main.tex:5970-5973, 6280`). -/
theorem toyFreest16_strictlyFreer_fourAtom :
    IsStrictlyFreer toyFreest16Model.constAtoms toyFourAtomModel.constAtoms := by
  rw [IsStrictlyFreer_def, isFreer_iff_pos]
  refine ⟨fun a b hab ↦ ?_, .singleton .c₅, .singleton .c₁, ?_, ?_⟩
  · simp only [← AtomizedModel.modelLe_iff_satisfiesPos, AtomizedModel.modelLe_iff] at hab ⊢
    rintro ⟨φ₁, φ₂⟩ hφa
    rcases (AtomizedModel.mem_termAtoms _).mp hφa with ⟨c, hca, hφc⟩
    have hc_sub : toyFreest16Model.constAtoms c ⊆ toyFreest16Model.termAtoms b :=
      fun p hp ↦ hab ((AtomizedModel.mem_termAtoms _).mpr ⟨c, hca, hp⟩)
    rcases freest16_const_imp hc_sub with hvb | hcb | ht1 | ht2
    · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.v, hvb, by simp⟩
    · exact (AtomizedModel.mem_termAtoms _).mpr ⟨c, hcb, hφc⟩
    · have h1 : .c₁ ∈ b := ht1 0; have h2 : .c₂ ∈ b := ht1 1
      fin_cases φ₁
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₂, h2, by simp⟩
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₁, h1, by simp⟩
    · have h3 : .c₃ ∈ b := ht2 0; have h4 : .c₄ ∈ b := ht2 1
      fin_cases φ₂
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₃, h3, by simp⟩
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₄, h4, by simp⟩
  · rw [satisfiesNeg_iff]
    intro hle
    have hmem : (1, 2) ∈ evalTerm toyFreest16Model.constAtoms (.singleton .c₅) := by
      rw [← AtomizedModel.termAtoms_eq_evalTerm]; simp [toyT2Const]
    have hsub := hle hmem
    rw [← AtomizedModel.termAtoms_eq_evalTerm, AtomizedModel.termAtoms_singleton,
      mem_toyFreest16Model_constAtoms] at hsub
    simp [toyT1Const, toyT2Const] at hsub
  · rw [← AtomizedModel.modelLe_iff_satisfiesPos, AtomizedModel.modelLe_iff]
    intro φ hφ; simp at hφ

/-- `toyFreest16Model` (`fig:atomsFreest`) is strictly freer than `toyLeastFreeModel`
(`fig:atomsLeastFree`), separating `v ≤ c₁` (`main.tex:5970-5973, 6280`). -/
theorem toyFreest16_strictlyFreer_leastFree :
    IsStrictlyFreer toyFreest16Model.constAtoms toyLeastFreeModel.constAtoms := by
  rw [IsStrictlyFreer_def, isFreer_iff_pos]
  refine ⟨fun a b hab ↦ ?_, .singleton .v, .singleton .c₁, ?_, ?_⟩
  · simp only [← AtomizedModel.modelLe_iff_satisfiesPos, AtomizedModel.modelLe_iff] at hab ⊢
    intro k hka
    rcases (AtomizedModel.mem_termAtoms _).mp hka with ⟨c, hca, hkc⟩
    have hc_sub : toyFreest16Model.constAtoms c ⊆ toyFreest16Model.termAtoms b :=
      fun p hp ↦ hab ((AtomizedModel.mem_termAtoms _).mpr ⟨c, hca, hp⟩)
    rcases freest16_const_imp hc_sub with hvb | hcb | ht1 | ht2
    · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.v, hvb, by simp⟩
    · exact (AtomizedModel.mem_termAtoms _).mpr ⟨c, hcb, hkc⟩
    · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₁, ht1 0, by simp⟩
    · fin_cases k
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₃, ht2 0, by simp⟩
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₄, ht2 1, by simp⟩
      · exact (AtomizedModel.mem_termAtoms _).mpr ⟨.c₃, ht2 0, by simp⟩
  · rw [satisfiesNeg_iff]
    intro hle
    have hmem : (1, 0) ∈ evalTerm toyFreest16Model.constAtoms (.singleton .v) := by
      rw [← AtomizedModel.termAtoms_eq_evalTerm]; simp
    have hsub := hle hmem
    rw [← AtomizedModel.termAtoms_eq_evalTerm, AtomizedModel.termAtoms_singleton,
      mem_toyFreest16Model_constAtoms] at hsub
    simp [toyT1Const, toyT2Const] at hsub
  · rw [← AtomizedModel.modelLe_iff_satisfiesPos, AtomizedModel.modelLe_iff]
    intro k _; simp

/-- The iterative Full-Crossing freest model of `[v ≤ T₁⁺, v ≤ T₂⁺]` satisfies all of `toyRelSet`
(linking Section 3.4 of `main.tex` to `freestPosModel_models_of_consistent`). -/
theorem freestPosModel_models_toyRelSet :
    (freestPosModel [(.singleton .v, toyT1Pos), (.singleton .v, toyT2Pos)]).Models toyRelSet := by
  refine freestPosModel_models_of_consistent _ ?_
    (toyFourAtomModel.models_implies_consistent toyFourAtomModel_models)
  intro r
  rw [toyRelSet_pos_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ## Section 2: M x N Vertical-Bar Exact Atomization (`main.tex` Section 3.2, Appendix D) -/

/-- CNF map-index distributivity (`main.tex:5881, 7152`):
`(∃ j, ∀ i, P i j) ↔ (∀ f : β → α, ∃ j, P (f j) j)`. -/
theorem exists_forall_iff_forall_exists_fun {α : Type u} {β : Type v} (P : α → β → Prop) :
    (∃ j : β, ∀ i : α, P i j) ↔ ∀ f : β → α, ∃ j : β, P (f j) j := by
  constructor
  · rintro ⟨j, hj⟩ f
    exact ⟨j, hj (f j)⟩
  · intro h
    by_contra hnot
    push Not at hnot
    let f : β → α := fun j ↦ (hnot j).choose
    rcases h f with ⟨j, hj⟩
    exact (hnot j).choose_spec hj

/-- Dual map-index distributivity (`main.tex:7147`):
`(∀ j, ∃ i, P i j) ↔ (∃ f : β → α, ∀ j, P (f j) j)`. -/
theorem forall_exists_iff_exists_forall_fun {α : Type u} {β : Type v} (P : α → β → Prop) :
    (∀ j : β, ∃ i : α, P i j) ↔ ∃ f : β → α, ∀ j : β, P (f j) j :=
  Classical.skolem

/-- Constants for the $M \times N$ vertical-bar embedding (`main.tex:5781-5885`): target class
constant `target` and black/white pixel constants `pixel i j isBlack`. -/
inductive BarConst (M N : ℕ) : Type where
  /-- Target vertical-bar class constant $v$. -/
  | target
  /-- Pixel `(i, j)` in black (`isBlack = true`) or white (`isBlack = false`). -/
  | pixel (i : Fin M) (j : Fin N) (isBlack : Bool)
  deriving DecidableEq

/-- Semilattice term encoding an $M \times N$ Boolean image `img : Fin M → Fin N → Bool`. -/
def barImageTerm {M N : ℕ} (img : Fin M → Fin N → Bool) : FreeSemilatSup (BarConst M N) :=
  FreeSemilatSup.ofFinset
    (Finset.univ.image fun p : Fin M × Fin N ↦ BarConst.pixel p.1 p.2 (img p.1 p.2))

@[simp]
lemma mem_barImageTerm_iff {M N : ℕ} {img : Fin M → Fin N → Bool} {c : BarConst M N} :
    c ∈ barImageTerm img ↔ ∃ i : Fin M, ∃ j : Fin N, BarConst.pixel i j (img i j) = c := by
  simp [barImageTerm, Prod.exists]

/-- Exact finite atomized model for the $M \times N$ vertical-bar problem (`main.tex:5878, 7161`):
atoms are functions `σ : Fin N → Fin M` choosing one row per column (`M^N` atoms). -/
def exactBarModel (M N : ℕ) : FinAtomizedModel (BarConst M N) (Fin N → Fin M) where
  atoms := Finset.univ
  constAtoms c := match c with
    | .target => Finset.univ
    | .pixel i j true => Finset.univ.filter fun σ ↦ σ j = i
    | .pixel _ _ false => ∅
  subset_atoms _ _ _ := Finset.mem_univ _

lemma exactBarModel_atoms_def (M N : ℕ) :
    (exactBarModel M N).atoms = Finset.univ := by
  unfold exactBarModel; rfl

@[simp]
lemma mem_exactBarModel_constAtoms {M N : ℕ} (c : BarConst M N) (σ : Fin N → Fin M) :
    σ ∈ (exactBarModel M N).constAtoms c ↔
      match c with
      | .target => True
      | .pixel i j true => σ j = i
      | .pixel _ _ false => False := by
  cases c with
  | target => simp [exactBarModel]
  | pixel i j b => cases b <;> simp [exactBarModel]

lemma mem_exactBarModel_toAtomizedModel_constAtoms {M N : ℕ} (c : BarConst M N)
    (σ : Fin N → Fin M) :
    σ ∈ (exactBarModel M N).toAtomizedModel.constAtoms c ↔
      match c with
      | .target => True
      | .pixel i j true => σ j = i
      | .pixel _ _ false => False := by
  simp

/-- Exact atom count (`main.tex:5878, 7161`): `exactBarModel M N` has `M ^ N` atoms. -/
theorem exactBarModel_atoms_card (M N : ℕ) :
    (exactBarModel M N).atoms.card = M ^ N := by
  rw [exactBarModel_atoms_def, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Concrete atom counts for $2 \times 2$ (`4` atoms) and $3 \times 2$ (`9` atoms,
`main.tex:5884`). -/
theorem exactBarModel_two_two_and_three_two_cards :
    (exactBarModel 2 2).atoms.card = 4 ∧ (exactBarModel 3 2).atoms.card = 9 := by
  rw [exactBarModel_atoms_card, exactBarModel_atoms_card]; norm_num

/-- Exact vertical-bar classification (`main.tex:5784, 5881, 7158`): for all `M, N : ℕ` and any
$M \times N$ Boolean image `img`, `target ≤ barImageTerm img` holds in `exactBarModel M N` iff some
column `j : Fin N` is completely black (`∀ i : Fin M, img i j = true`). -/
theorem exactBarModel_classifies_image {M N : ℕ} (img : Fin M → Fin N → Bool) :
    (exactBarModel M N).toAtomizedModel.modelLe (.singleton .target) (barImageTerm img) ↔
      ∃ j : Fin N, ∀ i : Fin M, img i j = true := by
  rw [exists_forall_iff_forall_exists_fun (fun i j ↦ img i j = true)]
  rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton]
  constructor
  · intro h σ
    have hmem :=
      h (show σ ∈ (exactBarModel M N).toAtomizedModel.constAtoms .target by simp)
    rw [AtomizedModel.mem_termAtoms] at hmem
    rcases hmem with ⟨c, hc, hσc⟩
    rw [mem_barImageTerm_iff] at hc
    rcases hc with ⟨i, j, rfl⟩
    rw [mem_exactBarModel_toAtomizedModel_constAtoms] at hσc
    cases hval : img i j
    · simp [hval] at hσc
    · simp only [hval] at hσc
      exact ⟨j, hσc ▸ hval⟩
  · intro h σ _
    rcases h σ with ⟨j, hj⟩
    rw [AtomizedModel.mem_termAtoms]
    refine ⟨.pixel (σ j) j (img (σ j) j), mem_barImageTerm_iff.mpr ⟨σ j, j, rfl⟩, ?_⟩
    rw [mem_exactBarModel_toAtomizedModel_constAtoms, hj]

/-! ## Section 3: 15x15 Approximate Solution Bound (`main.tex` Section 3.3, Eq. (32)) -/

private lemma nine_tenths_pow_15_bounds :
    (0.20589 : ℝ) < (9 / 10 : ℝ) ^ 15 ∧ (9 / 10 : ℝ) ^ 15 < (0.2059 : ℝ) := by
  have h3 : (9 / 10 : ℝ) ^ 3 = (0.729 : ℝ) := by norm_num
  have h15 : (9 / 10 : ℝ) ^ 15 = ((0.729 : ℝ) ^ 5) := by
    calc (9 / 10 : ℝ) ^ 15 = ((9 / 10 : ℝ) ^ 3) ^ 5 := by ring
      _ = (0.729 : ℝ) ^ 5 := by rw [h3]
  rw [h15]
  constructor <;> norm_num

/-- Sharp upper bound for $A = 30$ atoms on the $15 \times 15$ vertical-bar grid with $10\%$
pixel noise (`main.tex:5905-5913`): `(1 - 0.9 ^ 15) ^ 30 < 1 / 1000`. -/
theorem approx_bar_15_30_lt : (1 - (9 / 10 : ℝ) ^ 15) ^ 30 < 1 / 1000 := by
  have hlow := nine_tenths_pow_15_bounds.1
  have hbase : 1 - (9 / 10 : ℝ) ^ 15 < (0.79411 : ℝ) := by linarith
  have hpos : 0 ≤ 1 - (9 / 10 : ℝ) ^ 15 := by
    have : (9 / 10 : ℝ) ^ 15 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hp30 : (1 - (9 / 10 : ℝ) ^ 15) ^ 30 < (0.79411 : ℝ) ^ 30 :=
    pow_lt_pow_left₀ hbase hpos (by norm_num)
  have hpow3 : (0.79411 : ℝ) ^ 3 < (0.50078 : ℝ) := by norm_num
  have hpow15 : (0.79411 : ℝ) ^ 15 < (0.0315 : ℝ) := by
    calc (0.79411 : ℝ) ^ 15 = ((0.79411 : ℝ) ^ 3) ^ 5 := by ring
      _ < (0.50078 : ℝ) ^ 5 := pow_lt_pow_left₀ hpow3 (by positivity) (by norm_num)
      _ < (0.0315 : ℝ) := by norm_num
  have hpow30 : (0.79411 : ℝ) ^ 30 < (1 : ℝ) / 1000 := by
    calc (0.79411 : ℝ) ^ 30 = ((0.79411 : ℝ) ^ 15) ^ 2 := by ring
      _ < (0.0315 : ℝ) ^ 2 := pow_lt_pow_left₀ hpow15 (by positivity) (by norm_num)
      _ < (1 : ℝ) / 1000 := by norm_num
  linarith

/-- Sharp lower bound for $A = 29$ atoms (`main.tex:5911`): `(1 - 0.9 ^ 15) ^ 29 > 1 / 1000`,
confirming `⌈log(1/1000) / log(1 - 0.9^15)⌉ = 30`. -/
theorem approx_bar_15_29_gt : (1 : ℝ) / 1000 < (1 - (9 / 10 : ℝ) ^ 15) ^ 29 := by
  have hhi := nine_tenths_pow_15_bounds.2
  have hbase : (0.7941 : ℝ) < 1 - (9 / 10 : ℝ) ^ 15 := by linarith
  have hp29 : (0.7941 : ℝ) ^ 29 < (1 - (9 / 10 : ℝ) ^ 15) ^ 29 :=
    pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
  have h2 : (0.6305 : ℝ) < (0.7941 : ℝ) ^ 2 := by norm_num
  have h4 : (0.3975 : ℝ) < (0.7941 : ℝ) ^ 4 := by
    calc (0.3975 : ℝ) < (0.6305 : ℝ) ^ 2 := by norm_num
      _ < ((0.7941 : ℝ) ^ 2) ^ 2 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      _ = (0.7941 : ℝ) ^ 4 := by ring
  have h8 : (0.158 : ℝ) < (0.7941 : ℝ) ^ 8 := by
    calc (0.158 : ℝ) < (0.3975 : ℝ) ^ 2 := by norm_num
      _ < ((0.7941 : ℝ) ^ 4) ^ 2 := pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
      _ = (0.7941 : ℝ) ^ 8 := by ring
  have h16 : (0.02496 : ℝ) < (0.7941 : ℝ) ^ 16 := by
    calc (0.02496 : ℝ) < (0.158 : ℝ) ^ 2 := by norm_num
      _ < ((0.7941 : ℝ) ^ 8) ^ 2 := pow_lt_pow_left₀ h8 (by norm_num) (by norm_num)
      _ = (0.7941 : ℝ) ^ 16 := by ring
  have h29_eq : (0.7941 : ℝ) ^ 29 =
      (0.7941 : ℝ) ^ 16 * (0.7941 : ℝ) ^ 8 * (0.7941 : ℝ) ^ 4 * (0.7941 : ℝ) := by ring
  nlinarith

/-- Exact integer threshold for `15 × 15` vertical-bar approximation (`main.tex:5911`):
`(1 - 0.9 ^ 15) ^ A < 1 / 1000 ↔ 30 ≤ A`. -/
theorem approx_bar_15_threshold_iff (A : ℕ) :
    (1 - (9 / 10 : ℝ) ^ 15) ^ A < 1 / 1000 ↔ 30 ≤ A := by
  have hp_pos : 0 < 1 - (9 / 10 : ℝ) ^ 15 := by linarith [nine_tenths_pow_15_bounds.2]
  have hp_lt1 : 1 - (9 / 10 : ℝ) ^ 15 < 1 := by
    have : (0 : ℝ) < (9 / 10 : ℝ) ^ 15 := by positivity
    linarith
  constructor
  · intro h
    by_contra hlt
    have hle29 : A ≤ 29 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    have hpow := pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) hle29
    linarith [approx_bar_15_29_gt]
  · intro hA
    have hpow := pow_le_pow_of_le_one (le_of_lt hp_pos) (le_of_lt hp_lt1) hA
    linarith [approx_bar_15_30_lt]

/-- Logarithmic threshold equivalence (`main.tex:5911`):
`(1 - 0.9 ^ 15) ^ A < 1 / 1000 ↔ log (1 / 1000) / log (1 - 0.9 ^ 15) < A`. -/
theorem approx_bar_15_log_iff (A : ℕ) :
    (1 - (9 / 10 : ℝ) ^ 15) ^ A < 1 / 1000 ↔
      Real.log (1 / 1000) / Real.log (1 - (9 / 10 : ℝ) ^ 15) < (A : ℝ) := by
  have hp_pos : 0 < 1 - (9 / 10 : ℝ) ^ 15 := by linarith [nine_tenths_pow_15_bounds.2]
  have hp_lt1 : 1 - (9 / 10 : ℝ) ^ 15 < 1 := by
    have : (0 : ℝ) < (9 / 10 : ℝ) ^ 15 := by positivity
    linarith
  have hlog_neg : Real.log (1 - (9 / 10 : ℝ) ^ 15) < 0 :=
    Real.log_neg hp_pos hp_lt1
  rw [← Real.log_lt_log_iff (pow_pos hp_pos A) (by norm_num), Real.log_pow,
    div_lt_iff_of_neg hlog_neg]

/-! ## Section 4: Appendix D Map Index, 5-Quantifier CNF, and Inverse-Atom Intersection -/

/-- Map-index product equivalence (`main.tex:7136`): functions `α → β × γ` identify canonically
with pairs `(α → β) × (α → γ)`. -/
def mapIndexProdEquiv (α : Type u) (β : Type v) (γ : Type w) :
    (α → β × γ) ≃ (α → β) × (α → γ) where
  toFun f := (fun a ↦ (f a).1, fun a ↦ (f a).2)
  invFun p a := (p.1 a, p.2 a)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma mapIndexProdEquiv_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β × γ) :
    mapIndexProdEquiv α β γ f = (fun a ↦ (f a).1, fun a ↦ (f a).2) := by
  unfold mapIndexProdEquiv; rfl

/-- Map-index currying equivalence (`main.tex:7141`): functions `α → (β → γ)` identify canonically
with functions `α × β → γ`. -/
def mapIndexCurryEquiv (α : Type u) (β : Type v) (γ : Type w) :
    (α → β → γ) ≃ (α × β → γ) :=
  (Equiv.curry α β γ).symm

@[simp]
lemma mapIndexCurryEquiv_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (p : α × β) :
    mapIndexCurryEquiv α β γ f p = f p.1 p.2 := by
  unfold mapIndexCurryEquiv; rfl

/-- Index-extension padding with `False` (`main.tex:7177-7191`): a conjunction of two `∃`
disjunctions merges into a single `∀ s : Bool, ∃ r : α ⊕ γ, ∀ j : β` form when `β` is nonempty. -/
theorem indexExtend_conj_disj {α : Type u} {β : Type v} {γ : Type w} [Nonempty β]
    (P : α → β → Prop) (Q : γ → Prop) :
    ((∃ i : α, ∀ j : β, P i j) ∧ (∃ u : γ, Q u)) ↔
      ∀ s : Bool, ∃ r : α ⊕ γ, ∀ j : β,
        match s, r with
        | true, .inl i => P i j
        | false, .inr u => Q u
        | _, _ => False := by
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ s
    cases s
    · exact ⟨.inr u, fun _ ↦ hu⟩
    · exact ⟨.inl i, hi⟩
  · intro h
    obtain ⟨r1, hr1⟩ := h true
    obtain ⟨r2, hr2⟩ := h false
    obtain ⟨j₀⟩ := ‹Nonempty β›
    cases r1 with
    | inl i =>
      cases r2 with
      | inl _ => exact False.elim (hr2 j₀)
      | inr u => exact ⟨⟨i, hr1⟩, ⟨u, hr2 j₀⟩⟩
    | inr _ => exact False.elim (hr1 j₀)

/-- Atomic literal values occurring in Appendix D first-order formulas (`main.tex:7202`):
a constant inclusion `(c_k < I)`, trivial `true`, or trivial `false`. -/
inductive ClauseLit (C : Type u) : Type u where
  /-- Constant inclusion literal `c < I`. -/
  | pos (c : C) : ClauseLit C
  /-- Tautological trivial literal `true`. -/
  | trivTrue : ClauseLit C
  /-- Contradictory trivial literal `false`. -/
  | trivFalse : ClauseLit C
  deriving DecidableEq

/-- Truth value of a `ClauseLit C` in an atomized model `M` at term `I`. -/
def evalClauseLit {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (I : FreeSemilatSup C) : ClauseLit C → Prop
  | .pos c => M.modelLe (FreeSemilatSup.singleton c) I
  | .trivTrue => True
  | .trivFalse => False

@[simp]
lemma evalClauseLit_pos {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (I : FreeSemilatSup C) (c : C) :
    evalClauseLit M I (.pos c) ↔ M.modelLe (FreeSemilatSup.singleton c) I :=
  Iff.rfl

@[simp]
lemma evalClauseLit_trivTrue {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (I : FreeSemilatSup C) : evalClauseLit M I .trivTrue ↔ True :=
  Iff.rfl

@[simp]
lemma evalClauseLit_trivFalse {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (I : FreeSemilatSup C) : evalClauseLit M I .trivFalse ↔ False :=
  Iff.rfl

/-- Five-quantifier direct formula `(∃ a, ∀ b, ∃ c, ¬ ∀ d, ∃ e, P a b c d e)` (`main.tex:7196`).
-/
def fiveQuantDirect {α β γ δ ε : Type*} (P : α → β → γ → δ → ε → Prop) : Prop :=
  ∃ a, ∀ b, ∃ c, ¬ (∀ d, ∃ e, P a b c d e)

lemma fiveQuantDirect_def {α β γ δ ε : Type*} (P : α → β → γ → δ → ε → Prop) :
    fiveQuantDirect P = ∃ a, ∀ b, ∃ c, ¬ (∀ d, ∃ e, P a b c d e) := by
  unfold fiveQuantDirect; rfl

/-- Exact CNF expansion of `fiveQuantDirect` (`main.tex:7208-7223`): pushes `¬` inward and applies
the map-index distributivity law twice, yielding atoms indexed by `(f : α → β, h : α × γ × δ → ε)`
and clauses indexed by `(a : α, c : γ, d : δ)`. -/
theorem fiveQuantDirect_cnf_iff {α β γ δ ε : Type*} (P : α → β → γ → δ → ε → Prop) :
    fiveQuantDirect P ↔
      ∀ (f : α → β) (h : α × γ × δ → ε),
        ∃ (a : α) (c : γ) (d : δ), ¬ P a (f a) c d (h (a, c, d)) := by
  rw [fiveQuantDirect_def]
  have hpush : (∃ a, ∀ b, ∃ c, ¬ (∀ d, ∃ e, P a b c d e)) ↔
      ∃ a, ∀ b, ∃ (c : γ) (d : δ), ∀ e, ¬ P a b c d e := by
    simp only [not_forall, not_exists]
  rw [hpush]
  trans (∀ f : α → β, ∃ a : α, ∃ (c : γ) (d : δ), ∀ e : ε, ¬ P a (f a) c d e)
  · constructor
    · rintro ⟨a, ha⟩ f
      rcases ha (f a) with ⟨c, d, hcd⟩
      exact ⟨a, c, d, hcd⟩
    · intro h
      by_contra hnot
      push Not at hnot
      let f : α → β := fun a ↦ (hnot a).choose
      rcases h f with ⟨a, c, d, hcd⟩
      rcases (hnot a).choose_spec c d with ⟨e, he⟩
      exact hcd e he
  · constructor
    · intro h f hfun
      rcases h f with ⟨a, c, d, hcd⟩
      exact ⟨a, c, d, hcd (hfun (a, c, d))⟩
    · intro h f
      by_contra hnot
      push Not at hnot
      let hfun : α × γ × δ → ε := fun p ↦ (hnot p.1 p.2.1 p.2.2).choose
      rcases h f hfun with ⟨a, c, d, hcd⟩
      exact hcd (hnot a c d).choose_spec

/-- Exact CNF expansion of the inverse formula `¬ fiveQuantDirect P` (`main.tex:7228-7236`),
yielding atoms indexed by `(a : α, g : β → γ × δ)` and clauses indexed by `(b : β, e : ε)`. -/
theorem fiveQuantInverse_cnf_iff {α β γ δ ε : Type*} (P : α → β → γ → δ → ε → Prop) :
    ¬ fiveQuantDirect P ↔
      ∀ (a : α) (g : β → γ × δ), ∃ (b : β) (e : ε), P a b (g b).1 (g b).2 e := by
  rw [fiveQuantDirect_def]
  simp only [not_exists, not_forall, not_not]
  constructor
  · intro h a g
    rcases h a with ⟨b, hb⟩
    rcases hb (g b).1 (g b).2 with ⟨e, he⟩
    exact ⟨b, e, he⟩
  · intro h a
    by_contra hnot
    push Not at hnot
    let g : β → γ × δ := fun b ↦ ((hnot b).choose, (hnot b).choose_spec.choose)
    rcases h a g with ⟨b, e, he⟩
    exact (hnot b).choose_spec.choose_spec e he

/-- Constants appearing in the direct CNF clause indexed by `(f, h)` (`main.tex:7220, 7245`). -/
def directAtomConsts {α β γ δ ε : Type*} {C : Type u}
    (g : α → β → γ → δ → ε → ClauseLit C) (f : α → β) (h : α × γ × δ → ε) : Set C :=
  {c₀ : C | ∃ a' c' d', g a' (f a') c' d' (h (a', c', d')) = .pos c₀}

/-- Constants appearing in the inverse CNF clause indexed by `(a, k)` (`main.tex:7234, 7245`). -/
def inverseAtomConsts {α β γ δ ε : Type*} {C : Type u}
    (g : α → β → γ → δ → ε → ClauseLit C) (a : α) (k : β → γ × δ) : Set C :=
  {c₀ : C | ∃ b' e', g a b' (k b').1 (k b').2 e' = .pos c₀}

/-- Exact atom counts and upper bounds on clause constant counts for `fiveQuantDirect` and
`¬ fiveQuantDirect` (`main.tex:7217, 7223, 7231`):
direct has `|β|^|α| * |ε|^(|α|*|γ|*|δ|)` atoms and clause size at most `|α|*|γ|*|δ|`;
inverse has `|α| * (|γ|*|δ|)^|β|` atoms and clause size at most `|β|*|ε|`. -/
theorem fiveQuant_atom_and_clause_cards {α β γ δ ε : Type*} {C : Type u}
    [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ε]
    (g : α → β → γ → δ → ε → ClauseLit C)
    (f : α → β) (h : α × γ × δ → ε) (a : α) (k : β → γ × δ) :
    Nat.card ((α → β) × (α × γ × δ → ε)) =
      (Nat.card β) ^ (Nat.card α) *
        (Nat.card ε) ^ (Nat.card α * Nat.card γ * Nat.card δ) ∧
    Nat.card (α × γ × δ) = Nat.card α * Nat.card γ * Nat.card δ ∧
    Nat.card (α × (β → γ × δ)) =
      Nat.card α * (Nat.card γ * Nat.card δ) ^ (Nat.card β) ∧
    Nat.card (β × ε) = Nat.card β * Nat.card ε ∧
    (directAtomConsts g f h).Finite ∧
    Nat.card (directAtomConsts g f h) ≤ Nat.card α * Nat.card γ * Nat.card δ ∧
    (inverseAtomConsts g a k).Finite ∧
    Nat.card (inverseAtomConsts g a k) ≤ Nat.card β * Nat.card ε := by
  let φ : directAtomConsts g f h → α × γ × δ := fun x ↦
    (x.2.choose, x.2.choose_spec.choose, x.2.choose_spec.choose_spec.choose)
  have hφ : Function.Injective φ := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
    have h1' : g (φ ⟨c₁, hc₁⟩).1 (f (φ ⟨c₁, hc₁⟩).1) (φ ⟨c₁, hc₁⟩).2.1
        (φ ⟨c₁, hc₁⟩).2.2 (h (φ ⟨c₁, hc₁⟩)) = .pos c₁ :=
      hc₁.choose_spec.choose_spec.choose_spec
    have h2' : g (φ ⟨c₂, hc₂⟩).1 (f (φ ⟨c₂, hc₂⟩).1) (φ ⟨c₂, hc₂⟩).2.1
        (φ ⟨c₂, hc₂⟩).2.2 (h (φ ⟨c₂, hc₂⟩)) = .pos c₂ :=
      hc₂.choose_spec.choose_spec.choose_spec
    rw [← hEq] at h2'
    exact Subtype.ext (ClauseLit.pos.inj (h1'.symm.trans h2'))
  let ψ : inverseAtomConsts g a k → β × ε := fun x ↦
    (x.2.choose, x.2.choose_spec.choose)
  have hψ : Function.Injective ψ := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
    have h1' : g a (ψ ⟨c₁, hc₁⟩).1 (k (ψ ⟨c₁, hc₁⟩).1).1 (k (ψ ⟨c₁, hc₁⟩).1).2
        (ψ ⟨c₁, hc₁⟩).2 = .pos c₁ :=
      hc₁.choose_spec.choose_spec
    have h2' : g a (ψ ⟨c₂, hc₂⟩).1 (k (ψ ⟨c₂, hc₂⟩).1).1 (k (ψ ⟨c₂, hc₂⟩).1).2
        (ψ ⟨c₂, hc₂⟩).2 = .pos c₂ :=
      hc₂.choose_spec.choose_spec
    rw [← hEq] at h2'
    exact Subtype.ext (ClauseLit.pos.inj (h1'.symm.trans h2'))
  have : Finite (directAtomConsts g f h) := Finite.of_injective φ hφ
  have : Finite (inverseAtomConsts g a k) := Finite.of_injective ψ hψ
  refine ⟨?_, ?_, ?_, ?_, (directAtomConsts g f h).toFinite, ?_,
      (inverseAtomConsts g a k).toFinite, ?_⟩
  · simp [Nat.card_prod, Nat.card_fun, mul_assoc]
  · simp [Nat.card_prod, mul_assoc]
  · simp [Nat.card_prod, Nat.card_fun]
  · simp [Nat.card_prod]
  · simpa [Nat.card_prod, mul_assoc] using Nat.card_le_card_of_injective φ hφ
  · simpa [Nat.card_prod] using Nat.card_le_card_of_injective ψ hψ

/-- Inverse-atom intersection theorem (`main.tex:7245-7252`): any direct clause indexed by
`(f : α → β, h : α × γ × δ → ε)` and any inverse clause indexed by `(a : α, k : β → γ × δ)`
intersect at `(a, f a, (k (f a)).1, (k (f a)).2, h (a, (k (f a)).1, (k (f a)).2))`. When neither
clause contains a tautological `true` disjunct (so direct avoids `trivFalse` and inverse avoids
`trivTrue`), the intersecting literal is necessarily a genuine constant inclusion `.pos c₀` shared
by `directAtomConsts g f h` and `inverseAtomConsts g a k`, and no model `(M, I)` can simultaneously
falsify both clauses. -/
theorem inverseAtomIntersection {α β γ δ ε : Type*} {C : Type u}
    (g : α → β → γ → δ → ε → ClauseLit C)
    (f : α → β) (h : α × γ × δ → ε) (a : α) (k : β → γ × δ)
    (hNoDirectTrue : ∀ a' c' d', g a' (f a') c' d' (h (a', c', d')) ≠ .trivFalse)
    (hNoInverseTrue : ∀ b' e', g a b' (k b').1 (k b').2 e' ≠ .trivTrue) :
    let b := f a
    let c := (k b).1
    let d := (k b).2
    let e := h (a, c, d)
    (∃ c₀ : C, g a b c d e = .pos c₀ ∧
      c₀ ∈ directAtomConsts g f h ∧ c₀ ∈ inverseAtomConsts g a k) ∧
    (∀ {A : Type v} (M : AtomizedModel C A) (I : FreeSemilatSup C),
      ¬ ((∀ a' c' d', evalClauseLit M I (g a' (f a') c' d' (h (a', c', d')))) ∧
        (∀ b' e', ¬ evalClauseLit M I (g a b' (k b').1 (k b').2 e')))) := by
  intro b c d e
  refine ⟨?_, ?_⟩
  · cases hlit : g a b c d e with
    | pos c₀ =>
      exact ⟨c₀, rfl, ⟨a, c, d, hlit⟩, ⟨b, e, hlit⟩⟩
    | trivTrue => exact absurd hlit (hNoInverseTrue b e)
    | trivFalse => exact absurd hlit (hNoDirectTrue a c d)
  · rintro A M I ⟨hdir, hinv⟩
    exact (hinv b e) (hdir a c d)

end Papers.arxiv_1803_05252
