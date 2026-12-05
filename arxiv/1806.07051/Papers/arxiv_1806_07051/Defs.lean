module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Saha, Krishnendu Rarhi, Abhishek
   Bhattacharya, "Systematization of a 256-bit lightweight block cipher Marvin",
   arXiv:1806.07051, https://arxiv.org/abs/1806.07051. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the 256-Bit Lightweight Block Cipher Marvin (`arXiv:1806.07051`)

This module defines the mathematical state spaces, cipher round functions, S-box circuit,
differential/linear cryptanalytic metrics, branch numbers, and four-round trail structures for
Sukanya Saha, Krishnendu Rarhi, and Abhishek Bhattacharya,
*"Systematization of a 256-bit lightweight block cipher Marvin"* (`arXiv:1806.07051`).

## Main definitions

* `LSState`, `lsSBoxLayer`, `lsLBoxLayer`, `lsRoundEquiv`, `lsEncryptEquiv`:
  the generic `(s, l)`-bit LS-design cipher (Algorithm 1, `main.tex:116-135`, ).
* `XLSState`, `MarvinState`, `xlsSBoxLayer`, `xlsLBoxLayer`, `xlsCoordPermEquiv`,
  `xlsRoundEquiv`, `xlsEncryptEquiv`: the generic `b(s · l)`-bit XLS-design cipher and the
  256-bit `4 × 4 × 16` Marvin state (Algorithm 2, `main.tex:137-186`).
* `marvinSBoxFun`: the 4-bit bitslice S-box circuit using 4 AND and 4 XOR gates
  (Algorithm 3, `main.tex:187-209`).
* `ddtCount`, `diffProb`, `diffUniformity`, `maxDiffProb`, `walshCoeff`, `linearCorr`,
  `linearPotential`, `maxAbsWalsh`, `maxLinearCorr`, `maxLinearPotential`:
  exact differential and linear approximation metrics on `Fin n → ZMod 2`.
* `bundleWeight`, `blockBundleWeight`, `blockWeight`, `marvinSetWeight`, `branchNumber`,
  `linearBranchNumber`, `blockBranchNumber`, `bundleBranchNumber`, `marvinSetBranchNumber`:
  weights and branch numbers for partitions of states (`main.tex:219-294`).
* `DiffTrail4`, `LinearTrail4`: genuine four-round differential and linear trails over
  alternating round transformations `ρᵃ = Θ ∘ γ` and `ρᵇ = θ ∘ γ` (`main.tex:280-303`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1806_07051

/-! ### 1. State spaces and LS / XLS cipher layers -/

/-- The `s × l` binary matrix state of an LS-design cipher with `s`-bit S-boxes on columns and
`l`-bit L-boxes on rows (Algorithm 1, `main.tex:116-135`). -/
abbrev LSState (s l : ℕ) : Type := Fin s → Fin l → ZMod 2

/-- The `b × s × l` binary tensor state of an Extended LS (XLS) design cipher consisting of `b`
blocks of `s × l` bits (Algorithm 2, `main.tex:158-186`). -/
abbrev XLSState (b s l : ℕ) : Type := Fin b → Fin s → Fin l → ZMod 2

/-- The 256-bit state space of Marvin: `4` blocks of `4 × 16` bits (`main.tex:138-139, 186`). -/
abbrev MarvinState : Type := XLSState 4 4 16

/-- Extract the `c`-th `s`-bit column (bundle) of an `LSState s l`. -/
@[expose] def lsColumn {s l : ℕ} (X : LSState s l) (c : Fin l) : Fin s → ZMod 2 :=
  fun r ↦ X r c

/-- Columnwise S-box layer of an LS-design (Algorithm 1, `main.tex:121-123`). -/
@[expose] def lsSBoxLayer {s l : ℕ} (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (X : LSState s l) : LSState s l :=
  fun r c ↦ S (lsColumn X c) r

/-- Rowwise L-box layer of an LS-design (Algorithm 1, `main.tex:124-126`). -/
@[expose] def lsLBoxLayer {s l : ℕ} (L : (Fin l → ZMod 2) → (Fin l → ZMod 2))
    (X : LSState s l) : LSState s l :=
  fun r ↦ L (X r)

/-- Bijective columnwise S-box layer on `LSState s l`. -/
def lsSBoxEquiv {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2)) : Equiv.Perm (LSState s l) where
  toFun := lsSBoxLayer S
  invFun := lsSBoxLayer S.symm
  left_inv X := by
    funext r c
    change S.symm (fun r' ↦ S (lsColumn X c) r') r = X r c
    simp [lsColumn]
  right_inv X := by
    funext r c
    change S (fun r' ↦ S.symm (lsColumn X c) r') r = X r c
    simp [lsColumn]

@[simp] theorem lsSBoxEquiv_apply {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2)) (X : LSState s l) :
    lsSBoxEquiv S X = lsSBoxLayer S X := by
  rfl

@[simp] theorem lsSBoxEquiv_symm_apply {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (X : LSState s l) :
    (lsSBoxEquiv S).symm X = lsSBoxLayer S.symm X := by
  rfl

/-- Bijective rowwise L-box layer on `LSState s l`. -/
def lsLBoxEquiv {s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2)) : Equiv.Perm (LSState s l) where
  toFun := lsLBoxLayer L
  invFun := lsLBoxLayer L.symm
  left_inv X := by
    funext r
    exact L.symm_apply_apply (X r)
  right_inv X := by
    funext r
    exact L.apply_symm_apply (X r)

@[simp] theorem lsLBoxEquiv_apply {s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2)) (X : LSState s l) :
    lsLBoxEquiv L X = lsLBoxLayer L X := by
  rfl

@[simp] theorem lsLBoxEquiv_symm_apply {s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2))
    (X : LSState s l) :
    (lsLBoxEquiv L).symm X = lsLBoxLayer L.symm X := by
  rfl

/-- Key/constant XOR addition as an involution on any `ZMod 2`-vector space (e.g. `LSState` or
`XLSState`). -/
def xorAddEquiv {α : Type*} [AddCommGroup α] (hneg : ∀ x : α, x + x = 0) (k : α) :
    Equiv.Perm α where
  toFun x := x + k
  invFun x := x + k
  left_inv x := by dsimp; rw [add_assoc, hneg k, add_zero]
  right_inv x := by dsimp; rw [add_assoc, hneg k, add_zero]

@[simp] theorem xorAddEquiv_apply {α : Type*} [AddCommGroup α] (hneg : ∀ x : α, x + x = 0)
    (k x : α) : xorAddEquiv hneg k x = x + k := by
  rfl

theorem xorAddEquiv_symm_apply {α : Type*} [AddCommGroup α] (hneg : ∀ x : α, x + x = 0)
    (k x : α) : (xorAddEquiv hneg k).symm x = x + k := by
  rfl

@[simp] theorem xorAddEquiv_symm {α : Type*} [AddCommGroup α] (hneg : ∀ x : α, x + x = 0) (k : α) :
    (xorAddEquiv hneg k).symm = xorAddEquiv hneg k := by
  ext x
  rfl

/-- In characteristic `2`, every `LSState` satisfies `X + X = 0`. -/
theorem lsState_add_self {s l : ℕ} (X : LSState s l) : X + X = 0 := by
  funext r c
  exact CharTwo.add_self_eq_zero (X r c)

/-- In characteristic `2`, every `XLSState` satisfies `X + X = 0`. -/
theorem xlsState_add_self {b s l : ℕ} (X : XLSState b s l) : X + X = 0 := by
  funext blk r c
  exact CharTwo.add_self_eq_zero (X blk r c)

/-- Single round of an LS-design cipher: columnwise S-box, rowwise L-box, then XOR with
`K + C` (Algorithm 1, `main.tex:120-128`). -/
def lsRoundEquiv {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K C : LSState s l) : Equiv.Perm (LSState s l) :=
  (lsSBoxEquiv S).trans ((lsLBoxEquiv L).trans (xorAddEquiv lsState_add_self (K + C)))

@[simp] theorem lsRoundEquiv_apply {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K C X : LSState s l) :
    lsRoundEquiv S L K C X = lsLBoxLayer L (lsSBoxLayer S X) + (K + C) := by
  rfl

/-- Full LS-design encryption: initial whitening `P ↦ P + K`, followed by one `lsRoundEquiv` per
round constant in `roundConsts` (Algorithm 1, `main.tex:116-135`). -/
def lsEncryptEquiv {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K : LSState s l)
    (roundConsts : List (LSState s l)) : Equiv.Perm (LSState s l) :=
  roundConsts.foldl (fun acc C ↦ acc.trans (lsRoundEquiv S L K C))
    (xorAddEquiv lsState_add_self K)

theorem lsEncryptEquiv_eq_foldl {s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K : LSState s l)
    (roundConsts : List (LSState s l)) :
    lsEncryptEquiv S L K roundConsts =
      roundConsts.foldl (fun acc C ↦ acc.trans (lsRoundEquiv S L K C))
        (xorAddEquiv lsState_add_self K) := by
  rfl

/-- Extract the `c`-th `s`-bit column (bundle) of block `blk` in an `XLSState b s l`
(`main.tex:182-183, 266`). -/
@[expose] def xlsBundle {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) (c : Fin l) :
    Fin s → ZMod 2 :=
  fun r ↦ X blk r c

theorem xlsBundle_apply {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) (c : Fin l) (r : Fin s) :
    xlsBundle X blk c r = X blk r c := by
  rfl

/-- Columnwise S-box layer applied independently to every `s`-bit column (bundle) across all `b`
blocks of an `XLSState b s l` (Algorithm 2, `main.tex:163-166`). -/
@[expose] def xlsSBoxLayer {b s l : ℕ} (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (X : XLSState b s l) : XLSState b s l :=
  fun blk r c ↦ S (xlsBundle X blk c) r

theorem xlsSBoxLayer_apply {b s l : ℕ} (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (X : XLSState b s l) (blk : Fin b) (r : Fin s) (c : Fin l) :
    xlsSBoxLayer S X blk r c = S (xlsBundle X blk c) r := by
  rfl

/-- Rowwise L-box layer applied independently to every `l`-bit row across all `b` blocks of an
`XLSState b s l` (Algorithm 2, `main.tex:170-172`). -/
@[expose] def xlsLBoxLayer {b s l : ℕ} (L : (Fin l → ZMod 2) → (Fin l → ZMod 2))
    (X : XLSState b s l) : XLSState b s l :=
  fun blk r ↦ L (X blk r)

theorem xlsLBoxLayer_apply {b s l : ℕ} (L : (Fin l → ZMod 2) → (Fin l → ZMod 2))
    (X : XLSState b s l) (blk : Fin b) (r : Fin s) :
    xlsLBoxLayer L X blk r = L (X blk r) := by
  rfl

/-- Matrix-induced rowwise L-box layer on `XLSState b s l` (`main.tex:241-254`). -/
@[expose] def xlsMatrixLBoxLayer {b s l : ℕ} (M : Matrix (Fin l) (Fin l) (ZMod 2))
    (X : XLSState b s l) : XLSState b s l :=
  xlsLBoxLayer M.mulVec X

theorem xlsMatrixLBoxLayer_apply {b s l : ℕ} (M : Matrix (Fin l) (Fin l) (ZMod 2))
    (X : XLSState b s l) (blk : Fin b) (r : Fin s) :
    xlsMatrixLBoxLayer M X blk r = M.mulVec (X blk r) := by
  rfl

/-- Bijective columnwise S-box layer on `XLSState b s l`. -/
def xlsSBoxEquiv {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2)) :
    Equiv.Perm (XLSState b s l) where
  toFun := xlsSBoxLayer S
  invFun := xlsSBoxLayer S.symm
  left_inv X := by
    funext blk r c
    change S.symm (fun r' ↦ S (xlsBundle X blk c) r') r = X blk r c
    simp [xlsBundle]
  right_inv X := by
    funext blk r c
    change S (fun r' ↦ S.symm (xlsBundle X blk c) r') r = X blk r c
    simp [xlsBundle]

@[simp] theorem xlsSBoxEquiv_apply {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (X : XLSState b s l) :
    xlsSBoxEquiv S X = xlsSBoxLayer S X := by
  rfl

@[simp] theorem xlsSBoxEquiv_symm_apply {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (X : XLSState b s l) :
    (xlsSBoxEquiv S).symm X = xlsSBoxLayer S.symm X := by
  rfl

/-- Bijective rowwise L-box layer on `XLSState b s l`. -/
def xlsLBoxEquiv {b s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2)) :
    Equiv.Perm (XLSState b s l) where
  toFun := xlsLBoxLayer L
  invFun := xlsLBoxLayer L.symm
  left_inv X := by
    funext blk r
    exact L.symm_apply_apply (X blk r)
  right_inv X := by
    funext blk r
    exact L.apply_symm_apply (X blk r)

@[simp] theorem xlsLBoxEquiv_apply {b s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2))
    (X : XLSState b s l) :
    xlsLBoxEquiv L X = xlsLBoxLayer L X := by
  rfl

@[simp] theorem xlsLBoxEquiv_symm_apply {b s l : ℕ} (L : Equiv.Perm (Fin l → ZMod 2))
    (X : XLSState b s l) :
    (xlsLBoxEquiv L).symm X = xlsLBoxLayer L.symm X := by
  rfl

/-- Bit-coordinate permutation layer on `XLSState b s l` induced by a bijection
`π : Equiv.Perm (Fin b × Fin s × Fin l)` sending input coordinate `p` to output coordinate `π p`
(modeling `PermuteSets` in `main.tex:219-239`). -/
def xlsCoordPermEquiv {b s l : ℕ} (π : Equiv.Perm (Fin b × Fin s × Fin l)) :
    Equiv.Perm (XLSState b s l) where
  toFun X blk r c :=
    let p := π.symm (blk, r, c)
    X p.1 p.2.1 p.2.2
  invFun X blk r c :=
    let p := π (blk, r, c)
    X p.1 p.2.1 p.2.2
  left_inv X := by
    funext blk r c
    simp
  right_inv X := by
    funext blk r c
    simp

@[simp] theorem xlsCoordPermEquiv_apply {b s l : ℕ}
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) (X : XLSState b s l)
    (blk : Fin b) (r : Fin s) (c : Fin l) :
    xlsCoordPermEquiv π X blk r c =
      X (π.symm (blk, r, c)).1 (π.symm (blk, r, c)).2.1 (π.symm (blk, r, c)).2.2 := by
  rfl

@[simp] theorem xlsCoordPermEquiv_symm_apply {b s l : ℕ}
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) (X : XLSState b s l)
    (blk : Fin b) (r : Fin s) (c : Fin l) :
    (xlsCoordPermEquiv π).symm X blk r c =
      X (π (blk, r, c)).1 (π (blk, r, c)).2.1 (π (blk, r, c)).2.2 := by
  rfl

/-- Unkeyed XLS round `L ∘ P ∘ S` (discarding key and round constant additions as in
`main.tex:270-272`). -/
def xlsUnkeyedRoundEquiv {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2)) :
    Equiv.Perm (XLSState b s l) :=
  (xlsSBoxEquiv S).trans (P.trans (xlsLBoxEquiv L))

@[simp] theorem xlsUnkeyedRoundEquiv_apply {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (X : XLSState b s l) :
    xlsUnkeyedRoundEquiv S P L X = xlsLBoxLayer L (P (xlsSBoxLayer S X)) := by
  rfl

/-- Single keyed round of an XLS-design cipher: S-box, `PermuteSets`, L-box, then XOR with
`K + C` (Algorithm 2, `main.tex:162-175`). -/
def xlsRoundEquiv {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K C : XLSState b s l) : Equiv.Perm (XLSState b s l) :=
  (xlsUnkeyedRoundEquiv S P L).trans (xorAddEquiv xlsState_add_self (K + C))

@[simp] theorem xlsRoundEquiv_apply {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K C X : XLSState b s l) :
    xlsRoundEquiv S P L K C X = xlsLBoxLayer L (P (xlsSBoxLayer S X)) + (K + C) := by
  rfl

@[simp] theorem xlsRoundEquiv_symm_apply {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K C Y : XLSState b s l) :
    (xlsRoundEquiv S P L K C).symm Y =
      xlsSBoxLayer S.symm (P.symm (xlsLBoxLayer L.symm (Y + (K + C)))) := by
  rfl

/-- Full XLS-design encryption: initial whitening `P ↦ P + K`, followed by one `xlsRoundEquiv`
per round constant in `roundConsts` (Algorithm 2, `main.tex:158-179`). -/
def xlsEncryptEquiv {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K : XLSState b s l) (roundConsts : List (XLSState b s l)) :
    Equiv.Perm (XLSState b s l) :=
  roundConsts.foldl (fun acc C ↦ acc.trans (xlsRoundEquiv S P L K C))
    (xorAddEquiv xlsState_add_self K)

theorem xlsEncryptEquiv_eq_foldl {b s l : ℕ} (S : Equiv.Perm (Fin s → ZMod 2))
    (P : Equiv.Perm (XLSState b s l)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K : XLSState b s l) (roundConsts : List (XLSState b s l)) :
    xlsEncryptEquiv S P L K roundConsts =
      roundConsts.foldl (fun acc C ↦ acc.trans (xlsRoundEquiv S P L K C))
        (xorAddEquiv xlsState_add_self K) := by
  rfl

/-! ### 2. Marvin's 4-bit S-box (Algorithm 3, `main.tex:192-209`) -/

/-- Marvin's 4-bit S-box circuit specified verbatim in Algorithm 3 (`main.tex:192-209`).
On input bits `(a, b, c, d) = (v 0, v 1, v 2, v 3)`, computes four AND gates (`z, q, m, n`) and
four XOR gates (`x, s, t, p`) and outputs `(a', b', c', d') = (p, x, s, t)`. -/
@[expose] def marvinSBoxFun (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let z := b * c
  let x := a + z
  let q := x * c
  let s := q + d
  let m := s * b
  let t := m + c
  let n := t * s
  let p := n + b
  ![p, x, s, t]

/-! ### 3. Differential and linear cryptanalysis metrics -/

/-- Entry `(Δin, Δout)` of the Difference Distribution Table (DDT) of an `n`-bit S-box `S`:
the number of inputs `x ∈ (Fin n → ZMod 2)` with `S (x + Δin) + S x = Δout`. -/
def ddtCount {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Δin Δout : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S (x + Δin) + S x = Δout).card

/-- Differential transition probability `Pr_x[S(x ⊕ Δin) ⊕ S(x) = Δout] = ddtCount / 2^n`. -/
noncomputable def diffProb {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Δin Δout : Fin n → ZMod 2) : ℝ :=
  (ddtCount S Δin Δout : ℝ) / (2 ^ n : ℝ)

/-- Differential uniformity of an `n`-bit S-box `S`: maximum DDT entry over all nonzero input
differences `Δin ≠ 0` and all output differences `Δout`. -/
def diffUniformity {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ p.1 ≠ 0).sup
    (fun p ↦ ddtCount S p.1 p.2)

/-- Maximum nontrivial differential probability `Pr_diff^max(S) = diffUniformity(S) / 2^n`
(`main.tex:190, 300`). -/
noncomputable def maxDiffProb {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℝ :=
  (diffUniformity S : ℝ) / (2 ^ n : ℝ)

/-- Integer Walsh–Hadamard coefficient `∑ x, (-1)^(a · x + b · S x)` of an `n`-bit S-box `S`. -/
def walshCoeff {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, if a ⬝ᵥ x + b ⬝ᵥ S x = 0 then (1 : ℤ) else -1

/-- Linear approximation correlation `C(a, b) = walshCoeff S a b / 2^n ∈ [-1, 1]`. -/
noncomputable def linearCorr {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) : ℝ :=
  (walshCoeff S a b : ℝ) / (2 ^ n : ℝ)

/-- Squared correlation (linear potential) `LP(a, b) = C(a, b)^2`. -/
noncomputable def linearPotential {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) : ℝ :=
  (linearCorr S a b) ^ 2

/-- Maximum nontrivial absolute Walsh–Hadamard coefficient `max_{b ≠ 0} |walshCoeff S a b|`. -/
def maxAbsWalsh {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ p.2 ≠ 0).sup
    (fun p ↦ (walshCoeff S p.1 p.2).natAbs)

/-- Maximum nontrivial linear correlation `max_{b ≠ 0} |C(a, b)|` (`main.tex:191, 298`). -/
noncomputable def maxLinearCorr {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℝ :=
  (maxAbsWalsh S : ℝ) / (2 ^ n : ℝ)

/-- Maximum nontrivial linear potential `max_{b ≠ 0} C(a, b)^2`. -/
noncomputable def maxLinearPotential {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℝ :=
  (maxLinearCorr S) ^ 2

theorem ddtCount_eq_card {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Δin Δout : Fin n → ZMod 2) :
    ddtCount S Δin Δout =
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S (x + Δin) + S x = Δout).card := by
  rfl

theorem diffProb_eq_div {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Δin Δout : Fin n → ZMod 2) :
    diffProb S Δin Δout = (ddtCount S Δin Δout : ℝ) / (2 ^ n : ℝ) := by
  rfl

theorem maxDiffProb_eq_div {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxDiffProb S = (diffUniformity S : ℝ) / (2 ^ n : ℝ) := by
  rfl

theorem walshCoeff_eq_sum {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a b : Fin n → ZMod 2) :
    walshCoeff S a b =
      ∑ x : Fin n → ZMod 2, if a ⬝ᵥ x + b ⬝ᵥ S x = 0 then (1 : ℤ) else -1 := by
  rfl

theorem maxLinearCorr_eq_div {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxLinearCorr S = (maxAbsWalsh S : ℝ) / (2 ^ n : ℝ) := by
  rfl

theorem maxLinearPotential_eq_sq {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxLinearPotential S = (maxLinearCorr S) ^ 2 := by
  rfl

theorem diffUniformity_eq_sup {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    diffUniformity S =
      (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ p.1 ≠ 0).sup
        (fun p ↦ ddtCount S p.1 p.2) := by
  rfl

theorem maxAbsWalsh_eq_sup {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxAbsWalsh S =
      (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ p.2 ≠ 0).sup
        (fun p ↦ (walshCoeff S p.1 p.2).natAbs) := by
  rfl

theorem ddtCount_zero_zero {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    ddtCount S 0 0 = 2 ^ n := by
  have hfilter :
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S (x + 0) + S x = 0) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero, iff_true]
    funext i
    exact CharTwo.add_self_eq_zero (S x i)
  rw [ddtCount, hfilter, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem diffProb_zero_zero {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    diffProb S 0 0 = 1 := by
  rw [diffProb, ddtCount_zero_zero]
  have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp [hne]

theorem diffProb_nonneg {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (Δin Δout : Fin n → ZMod 2) : 0 ≤ diffProb S Δin Δout := by
  unfold diffProb
  positivity

theorem maxDiffProb_nonneg {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    0 ≤ maxDiffProb S := by
  unfold maxDiffProb
  positivity

theorem diffProb_le_maxDiffProb {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    {Δin : Fin n → ZMod 2} (hΔ : Δin ≠ 0) (Δout : Fin n → ZMod 2) :
    diffProb S Δin Δout ≤ maxDiffProb S := by
  unfold diffProb maxDiffProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.le_sup
    (f := fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ ddtCount S p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (Δin, Δout), hΔ⟩)

theorem ddtCount_pos_iff_zero_of_injective {n : ℕ}
    {S : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hS : Function.Injective S)
    {Δin Δout : Fin n → ZMod 2} (hpos : 0 < ddtCount S Δin Δout) :
    Δin = 0 ↔ Δout = 0 := by
  rw [ddtCount, Finset.card_pos] at hpos
  rcases hpos with ⟨x, hx⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  constructor
  · rintro rfl
    rw [add_zero] at hx
    rw [← hx]
    funext i
    exact CharTwo.add_self_eq_zero (S x i)
  · intro h0
    rw [h0] at hx
    have heq : S (x + Δin) = S x := by
      have h1 := congrArg (· + S x) hx
      simp only [zero_add] at h1
      have h2 : S (x + Δin) + (S x + S x) = S x := by
        simpa [add_assoc] using h1
      have hself : S x + S x = 0 := by
        funext i
        exact CharTwo.add_self_eq_zero (S x i)
      simpa [hself] using h2
    have hxin := hS heq
    have hsub := congrArg (fun u ↦ x + u) hxin
    have hselfx : x + x = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero (x i)
    have h3 : (x + x) + Δin = x + x := by
      simpa [add_assoc] using hsub
    simpa [hselfx] using h3

theorem walshCoeff_zero_zero {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    walshCoeff S 0 0 = (2 ^ n : ℤ) := by
  unfold walshCoeff
  simp only [zero_dotProduct, add_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_ofNat]

theorem linearCorr_zero_zero {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    linearCorr S 0 0 = 1 := by
  rw [linearCorr, walshCoeff_zero_zero]
  have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp [hne]

theorem maxLinearCorr_nonneg {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    0 ≤ maxLinearCorr S := by
  unfold maxLinearCorr
  positivity

theorem abs_linearCorr_le_maxLinearCorr {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (a : Fin n → ZMod 2) {b : Fin n → ZMod 2} (hb : b ≠ 0) :
    |linearCorr S a b| ≤ maxLinearCorr S := by
  unfold linearCorr maxLinearCorr
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hle : (walshCoeff S a b).natAbs ≤ maxAbsWalsh S := by
    rw [maxAbsWalsh]
    refine Finset.le_sup
      (f := fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ (walshCoeff S p.1 p.2).natAbs)
      (b := (a, b)) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hb⟩
  have habs : |(walshCoeff S a b : ℝ)| = ((walshCoeff S a b).natAbs : ℝ) := by
    rcases le_or_gt 0 (walshCoeff S a b) with h | h
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ (walshCoeff S a b : ℝ) by exact_mod_cast h)]
      have hpos : ((walshCoeff S a b).natAbs : ℤ) = walshCoeff S a b := Int.natAbs_of_nonneg h
      have hposR : (((walshCoeff S a b).natAbs : ℤ) : ℝ) = (walshCoeff S a b : ℝ) :=
        congrArg (Int.cast : ℤ → ℝ) hpos
      simpa using hposR.symm
    · rw [abs_of_neg (show (walshCoeff S a b : ℝ) < 0 by exact_mod_cast h)]
      have hneg : ((walshCoeff S a b).natAbs : ℤ) = -walshCoeff S a b :=
        Int.ofNat_natAbs_of_nonpos (le_of_lt h)
      have hnegR : (((walshCoeff S a b).natAbs : ℤ) : ℝ) = ((-walshCoeff S a b : ℤ) : ℝ) :=
        congrArg (Int.cast : ℤ → ℝ) hneg
      simpa using hnegR.symm
  rw [habs]
  exact_mod_cast hle

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_sign_dotProduct_eq_zero {n : ℕ} {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (∑ x : Fin n → ZMod 2, if u ⬝ᵥ x = 0 then (1 : ℤ) else -1) = 0 := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hui : u i₀ = 1 := (zmod2_eq_zero_or_one (u i₀)).resolve_left hi₀
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun x ↦ x + Pi.single i₀ 1
      invFun := fun x ↦ x + Pi.single i₀ 1
      left_inv := fun x ↦ by
        funext j
        dsimp
        rw [add_assoc]
        simp [CharTwo.add_self_eq_zero]
      right_inv := fun x ↦ by
        funext j
        dsimp
        rw [add_assoc]
        simp [CharTwo.add_self_eq_zero] }
  have hflip : ∀ x : Fin n → ZMod 2,
      (if u ⬝ᵥ e x = 0 then (1 : ℤ) else -1) = -(if u ⬝ᵥ x = 0 then (1 : ℤ) else -1) := by
    intro x
    have hdot : u ⬝ᵥ (x + Pi.single i₀ 1) = u ⬝ᵥ x + 1 := by
      rw [dotProduct_add, dotProduct_single, mul_one, hui]
    change (if u ⬝ᵥ (x + Pi.single i₀ 1) = 0 then (1 : ℤ) else -1) = _
    rw [hdot]
    rcases zmod2_eq_zero_or_one (u ⬝ᵥ x) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hsum : (∑ x : Fin n → ZMod 2, if u ⬝ᵥ x = 0 then (1 : ℤ) else -1) =
      ∑ x : Fin n → ZMod 2, if u ⬝ᵥ e x = 0 then (1 : ℤ) else -1 :=
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  have hneg : (∑ x : Fin n → ZMod 2, if u ⬝ᵥ e x = 0 then (1 : ℤ) else -1) =
      -(∑ x : Fin n → ZMod 2, if u ⬝ᵥ x = 0 then (1 : ℤ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hflip x
  linarith

theorem walshCoeff_ne_zero_iff_zero_of_bijective {n : ℕ}
    {S : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hS : Function.Bijective S)
    {a b : Fin n → ZMod 2} (hw : walshCoeff S a b ≠ 0) :
    a = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    by_contra hb
    apply hw
    unfold walshCoeff
    simp only [zero_dotProduct, zero_add]
    let e := Equiv.ofBijective S hS
    have heq : (∑ x : Fin n → ZMod 2, if b ⬝ᵥ S x = 0 then (1 : ℤ) else -1) =
        ∑ y : Fin n → ZMod 2, if b ⬝ᵥ y = 0 then (1 : ℤ) else -1 :=
      Fintype.sum_equiv e (fun x ↦ if b ⬝ᵥ S x = 0 then (1 : ℤ) else -1)
        (fun y ↦ if b ⬝ᵥ y = 0 then (1 : ℤ) else -1) (fun _ ↦ rfl)
    rw [heq]
    exact sum_sign_dotProduct_eq_zero hb
  · rintro rfl
    by_contra ha
    apply hw
    unfold walshCoeff
    simp only [zero_dotProduct, add_zero]
    exact sum_sign_dotProduct_eq_zero ha

/-! ### 4. Weights and branch numbers (`main.tex:219-294`) -/

/-- Number of active `s`-bit columns (bundles) inside block `blk` of `X : XLSState b s l`. -/
def blockBundleWeight {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) : ℕ :=
  (Finset.univ.filter fun c : Fin l ↦ xlsBundle X blk c ≠ 0).card

/-- Total number of active `s`-bit columns (bundles) across all `b` blocks of `X : XLSState b s l`
(`main.tex:266`). -/
def bundleWeight {b s l : ℕ} (X : XLSState b s l) : ℕ :=
  (Finset.univ.filter fun p : Fin b × Fin l ↦ xlsBundle X p.1 p.2 ≠ 0).card

/-- Number of active (nonzero) blocks in `X : XLSState b s l` (the block partition `Ξ` of
`main.tex:266-294`). -/
def blockWeight {b s l : ℕ} (X : XLSState b s l) : ℕ :=
  (Finset.univ.filter fun blk : Fin b ↦ X blk ≠ 0).card

/-- Number of active 4-bit Sets in `X : MarvinState`, where each consecutive pair of columns
`{2p, 2p+1}` is split into top half (rows `0, 1`) and bottom half (rows `2, 3`)
(`main.tex:222-224`). -/
def marvinSetWeight (X : MarvinState) : ℕ :=
  (Finset.univ.filter fun s : Fin 4 × Fin 2 × Fin 8 ↦
    ∃ (dr dc : Fin 2),
      X s.1 ⟨2 * s.2.1.val + dr.val, by omega⟩ ⟨2 * s.2.2.val + dc.val, by omega⟩ ≠ 0).card

/-- Total number of nonzero bits in `X : XLSState b s l`. -/
def xlsBitWeight {b s l : ℕ} (X : XLSState b s l) : ℕ :=
  (Finset.univ.filter fun p : Fin b × Fin s × Fin l ↦ X p.1 p.2.1 p.2.2 ≠ 0).card

theorem blockBundleWeight_eq_card {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) :
    blockBundleWeight X blk =
      (Finset.univ.filter fun c : Fin l ↦ xlsBundle X blk c ≠ 0).card := by
  rfl

theorem bundleWeight_eq_card {b s l : ℕ} (X : XLSState b s l) :
    bundleWeight X =
      (Finset.univ.filter fun p : Fin b × Fin l ↦ xlsBundle X p.1 p.2 ≠ 0).card := by
  rfl

theorem blockWeight_eq_card {b s l : ℕ} (X : XLSState b s l) :
    blockWeight X = (Finset.univ.filter fun blk : Fin b ↦ X blk ≠ 0).card := by
  rfl

theorem marvinSetWeight_eq_card (X : MarvinState) :
    marvinSetWeight X =
      (Finset.univ.filter fun s : Fin 4 × Fin 2 × Fin 8 ↦
        ∃ (dr dc : Fin 2),
          X s.1 ⟨2 * s.2.1.val + dr.val, by omega⟩
            ⟨2 * s.2.2.val + dc.val, by omega⟩ ≠ 0).card := by
  rfl

theorem bundleWeight_eq_sum_blockBundleWeight {b s l : ℕ} (X : XLSState b s l) :
    bundleWeight X = ∑ blk : Fin b, blockBundleWeight X blk := by
  classical
  unfold bundleWeight blockBundleWeight
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem blockBundleWeight_eq_zero_iff {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) :
    blockBundleWeight X blk = 0 ↔ X blk = 0 := by
  unfold blockBundleWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext r c
    have hc := h (Finset.mem_univ c)
    push Not at hc
    exact congrFun hc r
  · intro h c _
    push Not
    funext r
    exact congrFun (congrFun h r) c

theorem blockBundleWeight_pos_iff {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) :
    0 < blockBundleWeight X blk ↔ X blk ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, blockBundleWeight_eq_zero_iff]

theorem bundleWeight_eq_zero_iff {b s l : ℕ} (X : XLSState b s l) :
    bundleWeight X = 0 ↔ X = 0 := by
  rw [bundleWeight_eq_sum_blockBundleWeight, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext blk
    exact (blockBundleWeight_eq_zero_iff X blk).mp (h blk (Finset.mem_univ blk))
  · intro h blk _
    exact (blockBundleWeight_eq_zero_iff X blk).mpr (congrFun h blk)

theorem blockWeight_eq_zero_iff {b s l : ℕ} (X : XLSState b s l) :
    blockWeight X = 0 ↔ X = 0 := by
  unfold blockWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext blk
    have hblk := h (Finset.mem_univ blk)
    push Not at hblk
    exact hblk
  · intro h blk _
    push Not
    exact congrFun h blk

/-- General branch number of a map `f : α → α` with respect to a weight function `w : α → ℕ`:
`B_w(f) = min_{x ≠ 0} (w(x) + w(f x))` (Daemen–Rijmen [5], `main.tex:232, 252, 289-293`). -/
noncomputable def branchNumber {α : Type*} [Zero α] (w : α → ℕ) (f : α → α) : ℕ :=
  sInf {d : ℕ | ∃ x : α, x ≠ 0 ∧ w x + w (f x) = d}

/-- Differential branch number of an `l`-bit map `M : (Fin l → ZMod 2) → (Fin l → ZMod 2)`
with respect to Hamming weight `hammingNorm` (`main.tex:252, 289, 292`). -/
noncomputable def linearBranchNumber {l : ℕ}
    (M : (Fin l → ZMod 2) → (Fin l → ZMod 2)) : ℕ :=
  branchNumber hammingNorm M

/-- Block-partition (`Ξ`) branch number `B(F, Ξ)` of a transformation `F` on `XLSState b s l`
(`main.tex:289-293`). -/
noncomputable def blockBranchNumber {b s l : ℕ}
    (F : XLSState b s l → XLSState b s l) : ℕ :=
  branchNumber blockWeight F

/-- Bundle-partition branch number of a transformation `F` on `XLSState b s l`. -/
noncomputable def bundleBranchNumber {b s l : ℕ}
    (F : XLSState b s l → XLSState b s l) : ℕ :=
  branchNumber bundleWeight F

/-- Four-bit Set-partition branch number of a transformation `F` on `MarvinState`. -/
noncomputable def marvinSetBranchNumber (F : MarvinState → MarvinState) : ℕ :=
  branchNumber marvinSetWeight F

theorem branchNumber_eq_sInf {α : Type*} [Zero α] (w : α → ℕ) (f : α → α) :
    branchNumber w f = sInf {d : ℕ | ∃ x : α, x ≠ 0 ∧ w x + w (f x) = d} := by
  rfl

theorem linearBranchNumber_eq {l : ℕ} (M : (Fin l → ZMod 2) → (Fin l → ZMod 2)) :
    linearBranchNumber M = branchNumber hammingNorm M := by
  rfl

theorem blockBranchNumber_eq {b s l : ℕ} (F : XLSState b s l → XLSState b s l) :
    blockBranchNumber F = branchNumber blockWeight F := by
  rfl

theorem bundleBranchNumber_eq {b s l : ℕ} (F : XLSState b s l → XLSState b s l) :
    bundleBranchNumber F = branchNumber bundleWeight F := by
  rfl

theorem marvinSetBranchNumber_eq (F : MarvinState → MarvinState) :
    marvinSetBranchNumber F = branchNumber marvinSetWeight F := by
  rfl

theorem branchNumber_le {α : Type*} [Zero α] (w : α → ℕ) (f : α → α) {x : α} (hx : x ≠ 0) :
    branchNumber w f ≤ w x + w (f x) :=
  Nat.sInf_le ⟨x, hx, rfl⟩

theorem le_branchNumber_iff {α : Type*} [Zero α] [Nontrivial α] (w : α → ℕ) (f : α → α)
    {k : ℕ} : k ≤ branchNumber w f ↔ ∀ x : α, x ≠ 0 → k ≤ w x + w (f x) := by
  have hne : {d : ℕ | ∃ x : α, x ≠ 0 ∧ w x + w (f x) = d}.Nonempty := by
    rcases exists_ne (0 : α) with ⟨x, hx⟩
    exact ⟨w x + w (f x), x, hx, rfl⟩
  rw [branchNumber, le_csInf_iff' hne]
  constructor
  · intro h x hx
    exact h (w x + w (f x)) ⟨x, hx, rfl⟩
  · rintro h d ⟨x, hx, rfl⟩
    exact h x hx

theorem exists_eq_branchNumber {α : Type*} [Zero α] [Nontrivial α] (w : α → ℕ) (f : α → α) :
    ∃ x : α, x ≠ 0 ∧ w x + w (f x) = branchNumber w f := by
  have hne : {d : ℕ | ∃ x : α, x ≠ 0 ∧ w x + w (f x) = d}.Nonempty := by
    rcases exists_ne (0 : α) with ⟨x, hx⟩
    exact ⟨w x + w (f x), x, hx, rfl⟩
  exact Nat.sInf_mem hne

/-- Single-bit basis vector in `XLSState b s l` equal to `1` at `(blk, r, c)` and `0`
elsewhere. -/
@[expose] def xlsUnitBit {b s l : ℕ} (blk : Fin b) (r : Fin s) (c : Fin l) : XLSState b s l :=
  fun blk' r' c' ↦ if blk' = blk ∧ r' = r ∧ c' = c then 1 else 0

theorem xlsUnitBit_apply {b s l : ℕ} (blk : Fin b) (r : Fin s) (c : Fin l)
    (blk' : Fin b) (r' : Fin s) (c' : Fin l) :
    xlsUnitBit blk r c blk' r' c' = if blk' = blk ∧ r' = r ∧ c' = c then 1 else 0 := by
  rfl

theorem xlsUnitBit_ne_zero {b s l : ℕ} (blk : Fin b) (r : Fin s) (c : Fin l) :
    xlsUnitBit blk r c ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrFun h blk) r) c
  simp [xlsUnitBit] at h1

theorem xlsCoordPermEquiv_xlsUnitBit {b s l : ℕ}
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) (blk : Fin b) (r : Fin s) (c : Fin l) :
    xlsCoordPermEquiv π (xlsUnitBit blk r c) =
      xlsUnitBit (π (blk, r, c)).1 (π (blk, r, c)).2.1 (π (blk, r, c)).2.2 := by
  funext blk' r' c'
  simp only [xlsCoordPermEquiv_apply, xlsUnitBit]
  have hiff :
      ((π.symm (blk', r', c')).1 = blk ∧
        (π.symm (blk', r', c')).2.1 = r ∧ (π.symm (blk', r', c')).2.2 = c) ↔
      (blk' = (π (blk, r, c)).1 ∧ r' = (π (blk, r, c)).2.1 ∧ c' = (π (blk, r, c)).2.2) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hp : π.symm (blk', r', c') = (blk, r, c) := Prod.ext h1 (Prod.ext h2 h3)
      have hq : (blk', r', c') = π (blk, r, c) := (Equiv.symm_apply_eq π).mp hp
      exact ⟨congrArg Prod.fst hq, congrArg (fun t ↦ t.2.1) hq, congrArg (fun t ↦ t.2.2) hq⟩
    · rintro ⟨h1, h2, h3⟩
      have hq : (blk', r', c') = π (blk, r, c) := Prod.ext h1 (Prod.ext h2 h3)
      have hp : π.symm (blk', r', c') = (blk, r, c) := (Equiv.symm_apply_eq π).mpr hq
      exact ⟨congrArg Prod.fst hp, congrArg (fun t ↦ t.2.1) hp, congrArg (fun t ↦ t.2.2) hp⟩
  by_cases h : (π.symm (blk', r', c')).1 = blk ∧
      (π.symm (blk', r', c')).2.1 = r ∧ (π.symm (blk', r', c')).2.2 = c
  · simp [hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-! ### 5. Four-round differential and linear trails (`main.tex:280-303`) -/

/-- A genuine nontrivial four-round differential trail over alternating round transformations
`ρᵇ = θ ∘ γ` and `ρᵃ = Θ ∘ γ` (and for `θ = Θ = L ∘ P`, four rounds of Marvin):
`x₀ —(S)—> y₀ —(θ)—> x₁ —(S)—> y₁ —(Θ)—> x₂ —(S)—> y₂ —(θ)—> x₃ —(S)—> y₃`.
Every S-box step is witnessed by a strictly positive DDT entry (`0 < ddtCount S`). -/
@[ext]
structure DiffTrail4 {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (θ : XLSState b s l → XLSState b s l)
    (Θ : XLSState b s l → XLSState b s l) where
  /-- Round 0 input difference (before `S`). -/
  x₀ : XLSState b s l
  /-- Round 0 output difference (after `S`). -/
  y₀ : XLSState b s l
  /-- Round 1 input difference (`x₁ = θ y₀`). -/
  x₁ : XLSState b s l
  /-- Round 1 output difference (after `S`). -/
  y₁ : XLSState b s l
  /-- Round 2 input difference (`x₂ = Θ y₁`). -/
  x₂ : XLSState b s l
  /-- Round 2 output difference (after `S`). -/
  y₂ : XLSState b s l
  /-- Round 3 input difference (`x₃ = θ y₂`). -/
  x₃ : XLSState b s l
  /-- Round 3 output difference (after `S`). -/
  y₃ : XLSState b s l
  /-- Every S-box transition in round 0 is realizable (`0 < ddtCount`). -/
  sbox₀ : ∀ blk c, 0 < ddtCount S (xlsBundle x₀ blk c) (xlsBundle y₀ blk c)
  /-- Linear diffusion between rounds 0 and 1. -/
  lin₀ : x₁ = θ y₀
  /-- Every S-box transition in round 1 is realizable (`0 < ddtCount`). -/
  sbox₁ : ∀ blk c, 0 < ddtCount S (xlsBundle x₁ blk c) (xlsBundle y₁ blk c)
  /-- Linear diffusion between rounds 1 and 2. -/
  lin₁ : x₂ = Θ y₁
  /-- Every S-box transition in round 2 is realizable (`0 < ddtCount`). -/
  sbox₂ : ∀ blk c, 0 < ddtCount S (xlsBundle x₂ blk c) (xlsBundle y₂ blk c)
  /-- Linear diffusion between rounds 2 and 3. -/
  lin₂ : x₃ = θ y₂
  /-- Every S-box transition in round 3 is realizable (`0 < ddtCount`). -/
  sbox₃ : ∀ blk c, 0 < ddtCount S (xlsBundle x₃ blk c) (xlsBundle y₃ blk c)
  /-- The trail is nontrivial. -/
  nontrivial : x₀ ≠ 0

/-- Total number of active S-boxes across the four rounds of a `DiffTrail4`. -/
def DiffTrail4.activeSBoxes {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θ Θ : XLSState b s l → XLSState b s l}
    (T : DiffTrail4 S θ Θ) : ℕ :=
  bundleWeight T.x₀ + bundleWeight T.x₁ + bundleWeight T.x₂ + bundleWeight T.x₃

theorem DiffTrail4.activeSBoxes_eq {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θ Θ : XLSState b s l → XLSState b s l} (T : DiffTrail4 S θ Θ) :
    T.activeSBoxes =
      bundleWeight T.x₀ + bundleWeight T.x₁ + bundleWeight T.x₂ + bundleWeight T.x₃ := by
  rfl

/-- Independent-round differential characteristic probability of a single S-box layer transition
`x → y`: product of `diffProb S (x_bundle) (y_bundle)` over all `b · l` bundles. -/
noncomputable def layerDiffProb {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (x y : XLSState b s l) : ℝ :=
  ∏ p : Fin b × Fin l, diffProb S (xlsBundle x p.1 p.2) (xlsBundle y p.1 p.2)

theorem layerDiffProb_eq_prod {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2)) (x y : XLSState b s l) :
    layerDiffProb S x y =
      ∏ p : Fin b × Fin l, diffProb S (xlsBundle x p.1 p.2) (xlsBundle y p.1 p.2) := by
  rfl

/-- Four-round differential characteristic probability of `T : DiffTrail4 S θ Θ`
(`main.tex:300`). -/
noncomputable def DiffTrail4.charProb {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θ Θ : XLSState b s l → XLSState b s l}
    (T : DiffTrail4 S θ Θ) : ℝ :=
  layerDiffProb S T.x₀ T.y₀ * layerDiffProb S T.x₁ T.y₁ *
    layerDiffProb S T.x₂ T.y₂ * layerDiffProb S T.x₃ T.y₃

theorem DiffTrail4.charProb_eq {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θ Θ : XLSState b s l → XLSState b s l} (T : DiffTrail4 S θ Θ) :
    T.charProb =
      layerDiffProb S T.x₀ T.y₀ * layerDiffProb S T.x₁ T.y₁ *
        layerDiffProb S T.x₂ T.y₂ * layerDiffProb S T.x₃ T.y₃ := by
  rfl

/-- A genuine nontrivial four-round linear trail over alternating round transformations with
dual/transpose linear layers `θT` and `ΘT`:
`u₀ —(S)—> v₀`, `v₀ = θT u₁`, `u₁ —(S)—> v₁`, `v₁ = ΘT u₂`, `u₂ —(S)—> v₂`, `v₂ = θT u₃`,
`u₃ —(S)—> v₃`. Every S-box step has nonzero Walsh–Hadamard correlation. -/
@[ext]
structure LinearTrail4 {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (θT : XLSState b s l → XLSState b s l)
    (ΘT : XLSState b s l → XLSState b s l) where
  /-- Round 0 input mask. -/
  u₀ : XLSState b s l
  /-- Round 0 output mask. -/
  v₀ : XLSState b s l
  /-- Round 1 input mask. -/
  u₁ : XLSState b s l
  /-- Round 1 output mask. -/
  v₁ : XLSState b s l
  /-- Round 2 input mask. -/
  u₂ : XLSState b s l
  /-- Round 2 output mask. -/
  v₂ : XLSState b s l
  /-- Round 3 input mask. -/
  u₃ : XLSState b s l
  /-- Round 3 output mask. -/
  v₃ : XLSState b s l
  /-- Every S-box step in round 0 has nonzero Walsh correlation. -/
  sbox₀ : ∀ blk c, walshCoeff S (xlsBundle u₀ blk c) (xlsBundle v₀ blk c) ≠ 0
  /-- Dual linear mask propagation between rounds 0 and 1. -/
  lin₀ : v₀ = θT u₁
  /-- Every S-box step in round 1 has nonzero Walsh correlation. -/
  sbox₁ : ∀ blk c, walshCoeff S (xlsBundle u₁ blk c) (xlsBundle v₁ blk c) ≠ 0
  /-- Dual linear mask propagation between rounds 1 and 2. -/
  lin₁ : v₁ = ΘT u₂
  /-- Every S-box step in round 2 has nonzero Walsh correlation. -/
  sbox₂ : ∀ blk c, walshCoeff S (xlsBundle u₂ blk c) (xlsBundle v₂ blk c) ≠ 0
  /-- Dual linear mask propagation between rounds 2 and 3. -/
  lin₂ : v₂ = θT u₃
  /-- Every S-box step in round 3 has nonzero Walsh correlation. -/
  sbox₃ : ∀ blk c, walshCoeff S (xlsBundle u₃ blk c) (xlsBundle v₃ blk c) ≠ 0
  /-- The trail is nontrivial. -/
  nontrivial : u₀ ≠ 0

/-- Total number of active S-boxes across the four rounds of a `LinearTrail4`. -/
def LinearTrail4.activeSBoxes {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θT ΘT : XLSState b s l → XLSState b s l}
    (T : LinearTrail4 S θT ΘT) : ℕ :=
  bundleWeight T.u₀ + bundleWeight T.u₁ + bundleWeight T.u₂ + bundleWeight T.u₃

theorem LinearTrail4.activeSBoxes_eq {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θT ΘT : XLSState b s l → XLSState b s l} (T : LinearTrail4 S θT ΘT) :
    T.activeSBoxes =
      bundleWeight T.u₀ + bundleWeight T.u₁ + bundleWeight T.u₂ + bundleWeight T.u₃ := by
  rfl

/-- Magnitude of the independent-round linear correlation across a single S-box layer `u → v`. -/
noncomputable def layerLinearCorr {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2))
    (u v : XLSState b s l) : ℝ :=
  ∏ p : Fin b × Fin l, |linearCorr S (xlsBundle u p.1 p.2) (xlsBundle v p.1 p.2)|

theorem layerLinearCorr_eq_prod {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2)) (u v : XLSState b s l) :
    layerLinearCorr S u v =
      ∏ p : Fin b × Fin l, |linearCorr S (xlsBundle u p.1 p.2) (xlsBundle v p.1 p.2)| := by
  rfl

/-- Four-round linear characteristic correlation magnitude of `T : LinearTrail4 S θT ΘT`
(`main.tex:298`). -/
noncomputable def LinearTrail4.charCorr {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θT ΘT : XLSState b s l → XLSState b s l}
    (T : LinearTrail4 S θT ΘT) : ℝ :=
  layerLinearCorr S T.u₀ T.v₀ * layerLinearCorr S T.u₁ T.v₁ *
    layerLinearCorr S T.u₂ T.v₂ * layerLinearCorr S T.u₃ T.v₃

theorem LinearTrail4.charCorr_eq {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)}
    {θT ΘT : XLSState b s l → XLSState b s l} (T : LinearTrail4 S θT ΘT) :
    T.charCorr =
      layerLinearCorr S T.u₀ T.v₀ * layerLinearCorr S T.u₁ T.v₁ *
        layerLinearCorr S T.u₂ T.v₂ * layerLinearCorr S T.u₃ T.v₃ := by
  rfl

end Papers.arxiv_1806_07051
