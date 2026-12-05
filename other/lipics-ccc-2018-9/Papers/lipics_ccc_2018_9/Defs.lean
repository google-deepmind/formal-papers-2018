module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.TreeProtocol
public import PaperLib.Computability.CommunicationComplexity.ProtocolTree
public import PaperLib.InformationTheory.Entropy.DiscreteBits

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Communication Complexity with Small Advantage

This module defines the core mathematical objects of Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- Two-party partial functions (`PartialCommFun`), single-party outer partial functions
  (`PartialFun`), and block composition `composeFun` ($f \circ g^n$).
- The gadgets and composed problems studied in the paper: `and2`, `threeEq`, `andFn`, `orFn`,
  `unambigOr`, `whichFn`, `setInter`, `tribes`, `tribesThreeEq`, `orTwoThreeEq`, `unambigInter`,
  `unambigThreeEq`, `whichUnambigInter`, `whichUnambigThreeEq`, and `tribesOuter`.
- Randomized two-party communication protocols (`RandCommProtocol`) with public and private
  randomness built on `CommunicationComplexity.CommTree`, together with worst-case communication
  cost (`worstCaseCost`), correctness (`IsCorrect`, `IsDistCorrect`), internal information cost
  (`internalIC`), and the complexity measures `randCC`, `distRandCC`, `infoComplexity`, and
  `distInfoComplexity`.
- Private-coin protocols (`PrivateCoinProtocol`) and their per-leaf rectangle probabilities
  `aliceLeafProb`, `bobLeafProb`, and $1 \times 2$ / $2 \times 1$ rectangle mutual informations
  `rowMutualInfo`, `colMutualInfo`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Finite `PMF` helpers -/

/-- The sum of the real-valued probabilities of a `PMF` on a finite type is `1`. -/
lemma sum_pmf_toReal {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have hsum : ∑ a : α, P a = 1 := by
    have hts : (∑' a : α, P a) = ∑ a : α, P a :=
      tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha
    rw [← hts, PMF.tsum_coe]
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top P a), hsum, ENNReal.toReal_one]

/-- Independent product of two probability mass functions. -/
def pmfProd {α β : Type*} (P : PMF α) (Q : PMF β) : PMF (α × β) :=
  P.bind fun a ↦ Q.map fun b ↦ (a, b)

@[simp]
lemma pmfProd_apply {α β : Type*} (P : PMF α) (Q : PMF β) (a : α) (b : β) :
    pmfProd P Q (a, b) = P a * Q b := by
  classical
  simp only [pmfProd, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a]
  · congr 1
    rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  · intro a' ha'
    simp [Ne.symm ha']

@[simp]
lemma pmfProd_map_fst {α β : Type*} (P : PMF α) (Q : PMF β) :
    (pmfProd P Q).map Prod.fst = P := by
  ext a
  classical
  have h : ((pmfProd P Q).map Prod.fst) a =
      ∑' x : α × β, if a = x.1 then P x.1 * Q x.2 else 0 := by
    rw [PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    rw [← pmfProd_apply]
  rw [h, tsum_prod (f := fun x y ↦ if a = x then P x * Q y else 0)]
  rw [tsum_eq_single a]
  · simp [ENNReal.tsum_mul_left, PMF.tsum_coe]
  · intro a' ha'
    simp [Ne.symm ha']

@[simp]
lemma pmfProd_map_snd {α β : Type*} (P : PMF α) (Q : PMF β) :
    (pmfProd P Q).map Prod.snd = Q := by
  ext b
  classical
  have h : ((pmfProd P Q).map Prod.snd) b =
      ∑' x : α × β, if b = x.2 then P x.1 * Q x.2 else 0 := by
    rw [PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    rw [← pmfProd_apply]
  rw [h, tsum_prod (f := fun x y ↦ if b = y then P x * Q y else 0)]
  have hinner : ∀ x : α, (∑' y : β, if b = y then P x * Q y else 0) = P x * Q b := by
    intro x
    rw [tsum_eq_single b]
    · simp
    · intro y hy
      simp [Ne.symm hy]
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The uniform `PMF` on `Bool`. -/
def pmfUnifBool : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

@[simp]
lemma pmfUnifBool_apply (b : Bool) : pmfUnifBool b = (2 : ℝ≥0∞)⁻¹ := by
  simp [pmfUnifBool]

/-! ### Partial functions, gadgets, and composition -/

/-- A single-party partial function on `A` with codomain `Z`. -/
@[ext]
structure PartialFun (A Z : Type*) where
  /-- Domain of promised inputs. -/
  dom : Set A
  /-- Output function (meaningful on `dom`). -/
  eval : A → Z

/-- A two-party partial function on `X × Y` with codomain `Z`. -/
@[ext]
structure PartialCommFun (X Y Z : Type*) where
  /-- Domain of promised input pairs. -/
  dom : Set (X × Y)
  /-- Output function (meaningful on `dom`). -/
  eval : X × Y → Z

/-- Promote a total two-party function to a `PartialCommFun`. -/
@[expose, simps]
def PartialCommFun.ofTotal {X Y Z : Type*} (f : X × Y → Z) : PartialCommFun X Y Z where
  dom := Set.univ
  eval := f

/-- Block composition $f \circ g^{\iota}$ of an outer partial function `f` with a two-party
partial function `g` (§1). -/
@[expose, simps]
def composeFun {ι X Y A Z : Type*} (f : PartialFun (ι → A) Z) (g : PartialCommFun X Y A) :
    PartialCommFun (ι → X) (ι → Y) Z where
  dom := {p | (∀ i, (p.1 i, p.2 i) ∈ g.dom) ∧ (fun i ↦ g.eval (p.1 i, p.2 i)) ∈ f.dom}
  eval p := f.eval (fun i ↦ g.eval (p.1 i, p.2 i))

/-- Two-party bitwise AND gadget $\mathrm{AND}_2 : \{0, 1\} \times \{0, 1\} \to \{0, 1\}$. -/
@[expose, simps]
def and2 : PartialCommFun Bool Bool Bool where
  dom := Set.univ
  eval p := p.1 && p.2

/-- Two-party equality gadget on trits $\mathrm{3EQ} : \{0, 1, 2\}^2 \to \{0, 1\}$ (§1.4). -/
@[expose, simps]
def threeEq : PartialCommFun (Fin 3) (Fin 3) Bool where
  dom := Set.univ
  eval p := decide (p.1 = p.2)

/-- Outer conjunction $\mathrm{AND}_n : \{0, 1\}^n \to \{0, 1\}$. -/
@[expose, simps]
def andFn (n : ℕ) : PartialFun (Fin n → Bool) Bool where
  dom := Set.univ
  eval z := decide (∀ i : Fin n, z i = true)

/-- Outer disjunction $\mathrm{OR}_n : \{0, 1\}^n \to \{0, 1\}$. -/
@[expose, simps]
def orFn (n : ℕ) : PartialFun (Fin n → Bool) Bool where
  dom := Set.univ
  eval z := decide (∃ i : Fin n, z i = true)

/-- Unambiguous disjunction $\mathrm{UNAMBIG\text{-}OR}_m$, i.e. $\mathrm{OR}_m$ restricted to
strings of Hamming weight $0$ or $1$ (§1.3). -/
@[expose, simps]
def unambigOr (m : ℕ) : PartialFun (Fin m → Bool) Bool where
  dom := {z | (Finset.univ.filter fun i ↦ z i = true).card ≤ 1}
  eval z := decide (∃ i : Fin m, z i = true)

/-- Partial function $\mathrm{WHICH}_\ell : \{0, 1\}^\ell \to [\ell]$ taking a string of Hamming
weight $1$ to its unique $1$-coordinate (§1.3). -/
@[expose]
def whichFn (ℓ : ℕ) (hℓ : 0 < ℓ) : PartialFun (Fin ℓ → Bool) (Fin ℓ) where
  dom := {z | (Finset.univ.filter fun i ↦ z i = true).card = 1}
  eval z := if h : ∃ i : Fin ℓ, z i = true then Classical.choose h else ⟨0, hℓ⟩

lemma whichFn_dom (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (whichFn ℓ hℓ).dom = {z | (Finset.univ.filter fun i ↦ z i = true).card = 1} := rfl

lemma whichFn_eval_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {z : Fin ℓ → Bool} {i : Fin ℓ}
    (hi : z i = true) (huniq : ∀ j : Fin ℓ, z j = true → j = i) :
    (whichFn ℓ hℓ).eval z = i := by
  have hex : ∃ k : Fin ℓ, z k = true := ⟨i, hi⟩
  simp only [whichFn, hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex)

lemma mem_whichFn_dom_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {z : Fin ℓ → Bool} :
    z ∈ (whichFn ℓ hℓ).dom ↔ ∃! i : Fin ℓ, z i = true := by
  rw [whichFn_dom, Set.mem_ofPred_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · have hmem : i ∈ Finset.univ.filter fun k ↦ z k = true := by
        rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp hmem).2
    · have hmem : j ∈ Finset.univ.filter fun k ↦ z k = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hi] at hmem
      exact Finset.mem_singleton.mp hmem
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩

/-- Set-intersection $\mathrm{SET\text{-}INTER}_m := \mathrm{OR}_m \circ \mathrm{AND}_2^m$
(§1.1). -/
def setInter (m : ℕ) : PartialCommFun (Fin m → Bool) (Fin m → Bool) Bool :=
  composeFun (orFn m) and2

/-- $\mathrm{TRIBES}_{\ell, m} := \mathrm{AND}_\ell \circ \mathrm{SET\text{-}INTER}_m^\ell$
(§1.1). -/
def tribes (ℓ m : ℕ) :
    PartialCommFun (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) Bool :=
  composeFun (andFn ℓ) (setInter m)

/-- Trit-gadget Tribes $\mathrm{TRIBES}'_{\ell, m} := \mathrm{AND}_\ell \circ \mathrm{OR}_m^\ell
\circ \mathrm{3EQ}^{\ell \times m}$ (§2.1). -/
def tribesThreeEq (ℓ m : ℕ) :
    PartialCommFun (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool :=
  composeFun (andFn ℓ) (composeFun (orFn m) threeEq)

/-- Two-gadget disjunction $\mathrm{OR}_2 \circ \mathrm{3EQ}^2$ (§2.1). -/
def orTwoThreeEq : PartialCommFun (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool :=
  composeFun (orFn 2) threeEq

/-- Unambiguous set-intersection
$\mathrm{UNAMBIG\text{-}INTER}_m := \mathrm{UNAMBIG\text{-}OR}_m \circ \mathrm{AND}_2^m$
(§1.3). -/
def unambigInter (m : ℕ) : PartialCommFun (Fin m → Bool) (Fin m → Bool) Bool :=
  composeFun (unambigOr m) and2

/-- Unambiguous trit-equality
$\mathrm{UNAMBIG\text{-}OR}_m \circ \mathrm{3EQ}^m$ (§1.4, §4.1). -/
def unambigThreeEq (m : ℕ) : PartialCommFun (Fin m → Fin 3) (Fin m → Fin 3) Bool :=
  composeFun (unambigOr m) threeEq

/-- Part-identification problem
$\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell$ (§1.3). -/
def whichUnambigInter (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    PartialCommFun (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) (Fin ℓ) :=
  composeFun (whichFn ℓ hℓ) (unambigInter m)

/-- Trit-gadget part-identification problem
$\mathrm{WHICH}_\ell \circ (\mathrm{UNAMBIG\text{-}OR}_m \circ \mathrm{3EQ}^m)^\ell$
(§1.4, §4.1). -/
def whichUnambigThreeEq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    PartialCommFun (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) (Fin ℓ) :=
  composeFun (whichFn ℓ hℓ) (unambigThreeEq m)

/-- Outer Tribes boolean function $\mathrm{AND}_2 \circ \mathrm{OR}_m^2$ for query complexity
(§1.2). -/
def tribesOuter (m : ℕ) (z : Fin 2 × Fin m → Bool) : Bool :=
  decide (∃ j : Fin m, z (0, j) = true) && decide (∃ j : Fin m, z (1, j) = true)

lemma tribes_dom (ℓ m : ℕ) : (tribes ℓ m).dom = Set.univ := by
  ext p
  simp [tribes, setInter, composeFun, andFn, orFn, and2]

lemma tribes_eval (ℓ m : ℕ) (x y : Fin ℓ → Fin m → Bool) :
    (tribes ℓ m).eval (x, y) =
      decide (∀ i : Fin ℓ, ∃ j : Fin m, x i j = true ∧ y i j = true) := by
  simp [tribes, setInter, composeFun, andFn, orFn, and2]

lemma tribesThreeEq_dom (ℓ m : ℕ) : (tribesThreeEq ℓ m).dom = Set.univ := by
  ext p
  simp [tribesThreeEq, composeFun, andFn, orFn, threeEq]

lemma tribesThreeEq_eval (ℓ m : ℕ) (x y : Fin ℓ → Fin m → Fin 3) :
    (tribesThreeEq ℓ m).eval (x, y) = decide (∀ i : Fin ℓ, ∃ j : Fin m, x i j = y i j) := by
  simp [tribesThreeEq, composeFun, andFn, orFn, threeEq]

lemma orTwoThreeEq_dom : orTwoThreeEq.dom = Set.univ := by
  ext p
  simp [orTwoThreeEq, composeFun, orFn, threeEq]

lemma orTwoThreeEq_eval (x y : Fin 2 → Fin 3) :
    orTwoThreeEq.eval (x, y) = decide (x 0 = y 0 ∨ x 1 = y 1) := by
  simp [orTwoThreeEq, composeFun, orFn, threeEq, Fin.exists_fin_two]

lemma unambigInter_dom (m : ℕ) :
    (unambigInter m).dom =
      {p | (Finset.univ.filter fun j : Fin m ↦ (p.1 j && p.2 j) = true).card ≤ 1} := by
  ext p
  simp [unambigInter, composeFun, unambigOr, and2]

lemma unambigInter_eval (m : ℕ) (x y : Fin m → Bool) :
    (unambigInter m).eval (x, y) = decide (∃ j : Fin m, x j = true ∧ y j = true) := by
  simp [unambigInter, composeFun, unambigOr, and2]

lemma unambigThreeEq_dom (m : ℕ) :
    (unambigThreeEq m).dom =
      {p | (Finset.univ.filter fun j : Fin m ↦ decide (p.1 j = p.2 j) = true).card ≤ 1} := by
  ext p
  simp [unambigThreeEq, composeFun, unambigOr, threeEq]

lemma unambigThreeEq_eval (m : ℕ) (x y : Fin m → Fin 3) :
    (unambigThreeEq m).eval (x, y) = decide (∃ j : Fin m, x j = y j) := by
  simp [unambigThreeEq, composeFun, unambigOr, threeEq]

lemma setInter_dom (m : ℕ) : (setInter m).dom = Set.univ := by
  ext p
  simp [setInter, composeFun, orFn, and2]

lemma setInter_eval (m : ℕ) (x y : Fin m → Bool) :
    (setInter m).eval (x, y) = decide (∃ j : Fin m, x j = true ∧ y j = true) := by
  simp [setInter, composeFun, orFn, and2]

lemma whichUnambigInter_dom (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    (whichUnambigInter ℓ m hℓ).dom =
      {p | (∀ i : Fin ℓ, (p.1 i, p.2 i) ∈ (unambigInter m).dom) ∧
        (fun i : Fin ℓ ↦ (unambigInter m).eval (p.1 i, p.2 i)) ∈ (whichFn ℓ hℓ).dom} := by rfl

lemma whichUnambigInter_eval (ℓ m : ℕ) (hℓ : 0 < ℓ)
    (x y : Fin ℓ → Fin m → Bool) :
    (whichUnambigInter ℓ m hℓ).eval (x, y) =
      (whichFn ℓ hℓ).eval (fun i : Fin ℓ ↦ (unambigInter m).eval (x i, y i)) := by rfl

lemma whichUnambigThreeEq_dom (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    (whichUnambigThreeEq ℓ m hℓ).dom =
      {p | (∀ i : Fin ℓ, (p.1 i, p.2 i) ∈ (unambigThreeEq m).dom) ∧
        (fun i : Fin ℓ ↦ (unambigThreeEq m).eval (p.1 i, p.2 i)) ∈ (whichFn ℓ hℓ).dom} := by rfl

lemma whichUnambigThreeEq_eval (ℓ m : ℕ) (hℓ : 0 < ℓ)
    (x y : Fin ℓ → Fin m → Fin 3) :
    (whichUnambigThreeEq ℓ m hℓ).eval (x, y) =
      (whichFn ℓ hℓ).eval (fun i : Fin ℓ ↦ (unambigThreeEq m).eval (x i, y i)) := by rfl

lemma tribesOuter_eq_true_iff (m : ℕ) (z : Fin 2 × Fin m → Bool) :
    tribesOuter m z = true ↔
      (∃ j : Fin m, z (0, j) = true) ∧ (∃ j : Fin m, z (1, j) = true) := by
  simp [tribesOuter]

/-! ### Randomized two-party communication protocols -/

/-- A randomized two-party communication protocol with finite public and private coins,
represented as a family of deterministic communication trees `CommTree` indexed by the public
coin outcome. -/
structure RandCommProtocol (X Y Z : Type*) where
  /-- Number of public coin outcomes. -/
  nPub : ℕ
  /-- Public coin space is nonempty. -/
  nPub_pos : 0 < nPub
  /-- Distribution over public coins. -/
  pubDist : PMF (Fin nPub)
  /-- Number of Alice's private coin outcomes. -/
  nAlice : ℕ
  /-- Alice's private coin space is nonempty. -/
  nAlice_pos : 0 < nAlice
  /-- Distribution over Alice's private coins. -/
  aliceDist : PMF (Fin nAlice)
  /-- Number of Bob's private coin outcomes. -/
  nBob : ℕ
  /-- Bob's private coin space is nonempty. -/
  nBob_pos : 0 < nBob
  /-- Distribution over Bob's private coins. -/
  bobDist : PMF (Fin nBob)
  /-- Communication tree executed for each public coin outcome. -/
  tree : Fin nPub → CommTree (X × Fin nAlice) (Y × Fin nBob) Z

/-- Worst-case communication cost $CC(P)$ of a randomized protocol. -/
def RandCommProtocol.worstCaseCost {X Y Z : Type*} (P : RandCommProtocol X Y Z) : ℕ :=
  Finset.univ.sup fun r : Fin P.nPub ↦ (P.tree r).depth

lemma RandCommProtocol.depth_le_worstCaseCost {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (r : Fin P.nPub) : (P.tree r).depth ≤ P.worstCaseCost :=
  Finset.le_sup (f := fun r : Fin P.nPub ↦ (P.tree r).depth) (Finset.mem_univ r)

lemma RandCommProtocol.worstCaseCost_le_iff {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (c : ℕ) : P.worstCaseCost ≤ c ↔ ∀ r : Fin P.nPub, (P.tree r).depth ≤ c := by
  simp [RandCommProtocol.worstCaseCost]

/-- Joint coin distribution `(rPub, (rAlice, rBob))` of a randomized protocol. -/
def RandCommProtocol.coinPMF {X Y Z : Type*} (P : RandCommProtocol X Y Z) :
    PMF (Fin P.nPub × Fin P.nAlice × Fin P.nBob) :=
  pmfProd P.pubDist (pmfProd P.aliceDist P.bobDist)

lemma RandCommProtocol.coinPMF_eq {X Y Z : Type*} (P : RandCommProtocol X Y Z) :
    P.coinPMF = pmfProd P.pubDist (pmfProd P.aliceDist P.bobDist) := by rfl

lemma RandCommProtocol.coinPMF_apply {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (r : Fin P.nPub) (rA : Fin P.nAlice) (rB : Fin P.nBob) :
    P.coinPMF (r, rA, rB) = P.pubDist r * (P.aliceDist rA * P.bobDist rB) := by
  simp [coinPMF, pmfProd_apply]

/-- Output distribution of `P` on fixed input `(x, y)`. -/
def RandCommProtocol.outputDist {X Y Z : Type*} (P : RandCommProtocol X Y Z) (x : X) (y : Y) :
    PMF Z :=
  P.coinPMF.map fun c ↦ (P.tree c.1).reachLabel (x, c.2.1) (y, c.2.2)

/-- Probability $\mathbb{P}[P(x, y) = z]$ that `P` outputs `z` on input `(x, y)`. -/
def RandCommProtocol.outputProb {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (P.outputDist x y z).toReal

lemma RandCommProtocol.outputProb_eq_sum {X Y Z : Type*} [DecidableEq Z]
    (P : RandCommProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    P.outputProb x y z =
      ∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
        if (P.tree r).reachLabel (x, rA) (y, rB) = z then
          (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
        else 0 := by
  simp only [outputProb, outputDist, PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.univ) (fun c hc ↦ absurd (Finset.mem_univ c) hc)]
  rw [ENNReal.toReal_sum (fun c _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top P.coinPMF c
    · exact ENNReal.zero_ne_top)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ ?_
  by_cases h : (P.tree r).reachLabel (x, rA) (y, rB) = z
  · simp [h, coinPMF, pmfProd_apply, ENNReal.toReal_mul, mul_assoc]
  · have h' : z ≠ (P.tree r).reachLabel (x, rA) (y, rB) := Ne.symm h
    simp [h, h']

lemma RandCommProtocol.outputProb_nonneg {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (x : X) (y : Y) (z : Z) : 0 ≤ P.outputProb x y z :=
  ENNReal.toReal_nonneg

lemma RandCommProtocol.outputProb_le_one {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (x : X) (y : Y) (z : Z) : P.outputProb x y z ≤ 1 := by
  simpa [outputProb] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ z)

lemma RandCommProtocol.sum_outputProb {X Y Z : Type*} [Fintype Z]
    (P : RandCommProtocol X Y Z) (x : X) (y : Y) :
    ∑ z : Z, P.outputProb x y z = 1 :=
  sum_pmf_toReal (P.outputDist x y)

/-- Probability that a boolean-output protocol `P` accepts (`outputs true`) on input `(x, y)`. -/
def RandCommProtocol.acceptProb {X Y : Type*} (P : RandCommProtocol X Y Bool)
    (x : X) (y : Y) : ℝ :=
  P.outputProb x y true

lemma RandCommProtocol.acceptProb_eq {X Y : Type*} (P : RandCommProtocol X Y Bool)
    (x : X) (y : Y) : P.acceptProb x y = P.outputProb x y true := by rfl

lemma RandCommProtocol.outputProb_false_eq_one_sub {X Y : Type*} (P : RandCommProtocol X Y Bool)
    (x : X) (y : Y) : P.outputProb x y false = 1 - P.acceptProb x y := by
  have h := P.sum_outputProb x y
  simp only [Fintype.sum_bool, acceptProb] at h ⊢
  linarith

/-- A protocol `P` is `p`-correct for `F` if on every `(x, y) ∈ F.dom`, it outputs `F.eval (x, y)`
with probability at least `p` (§1, §4.1). -/
def RandCommProtocol.IsCorrect {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (p : ℝ) (F : PartialCommFun X Y Z) : Prop :=
  ∀ xy ∈ F.dom, p ≤ P.outputProb xy.1 xy.2 (F.eval xy)

lemma RandCommProtocol.isCorrect_iff {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (p : ℝ) (F : PartialCommFun X Y Z) :
    P.IsCorrect p F ↔ ∀ xy ∈ F.dom, p ≤ P.outputProb xy.1 xy.2 (F.eval xy) := by rfl

/-- A protocol `P` is `(p, D)`-correct for `F` if over `(X, Y) ~ D` and the coins of `P`, it
outputs `F.eval (X, Y)` with probability at least `p` (§4.1). -/
def RandCommProtocol.IsDistCorrect {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (p : ℝ) (D : PMF (X × Y)) (F : PartialCommFun X Y Z) : Prop :=
  p ≤ ∑ xy : X × Y, (D xy).toReal * P.outputProb xy.1 xy.2 (F.eval xy)

lemma RandCommProtocol.isDistCorrect_iff {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (p : ℝ) (D : PMF (X × Y)) (F : PartialCommFun X Y Z) :
    P.IsDistCorrect p D F ↔
      p ≤ ∑ xy : X × Y, (D xy).toReal * P.outputProb xy.1 xy.2 (F.eval xy) := by rfl

/-- Transcript type of a randomized protocol: public coin together with reached leaf index. -/
abbrev RandCommProtocol.Transcript {X Y Z : Type*} (P : RandCommProtocol X Y Z) : Type :=
  Σ r : Fin P.nPub, Fin (P.tree r).numLeaves

/-- Joint probability space of input `(X, Y) ~ D` and independent coins `(R^pub, R_A, R_B)`. -/
def RandCommProtocol.jointPMF {X Y Z : Type*} (P : RandCommProtocol X Y Z) (D : PMF (X × Y)) :
    PMF ((X × Y) × Fin P.nPub × Fin P.nAlice × Fin P.nBob) :=
  pmfProd D P.coinPMF

lemma RandCommProtocol.jointPMF_eq {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (D : PMF (X × Y)) : P.jointPMF D = pmfProd D P.coinPMF := by rfl

lemma RandCommProtocol.jointPMF_apply {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (D : PMF (X × Y)) (xy : X × Y) (r : Fin P.nPub) (rA : Fin P.nAlice) (rB : Fin P.nBob) :
    P.jointPMF D (xy, r, rA, rB) = D xy * (P.pubDist r * (P.aliceDist rA * P.bobDist rB)) := by
  simp [jointPMF, coinPMF, pmfProd_apply]

/-- Transcript random variable on the joint sample space `P.jointPMF D`. -/
def RandCommProtocol.runTranscript {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (ω : (X × Y) × Fin P.nPub × Fin P.nAlice × Fin P.nBob) : P.Transcript :=
  ⟨ω.2.1, (P.tree ω.2.1).leafIndex (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)⟩

lemma RandCommProtocol.runTranscript_apply {X Y Z : Type*} (P : RandCommProtocol X Y Z)
    (ω : (X × Y) × Fin P.nPub × Fin P.nAlice × Fin P.nBob) :
    P.runTranscript ω = ⟨ω.2.1, (P.tree ω.2.1).leafIndex (ω.1.1, ω.2.2.1) (ω.1.2, ω.2.2.2)⟩ := by
  rfl

/-- Internal information cost $IC^{D'}(P) := \mathbb{I}(\tau; X \mid Y, R^{\mathrm{pub}}) +
\mathbb{I}(\tau; Y \mid X, R^{\mathrm{pub}})$ measured in bits (§4.1). -/
def RandCommProtocol.internalIC {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (D' : PMF (X × Y)) : ℝ :=
  condMutualInfoRVBits (P.jointPMF D') P.runTranscript (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2.1)) +
  condMutualInfoRVBits (P.jointPMF D') P.runTranscript (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1.1, ω.2.1))

lemma RandCommProtocol.internalIC_eq {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (D' : PMF (X × Y)) :
    P.internalIC D' =
      condMutualInfoRVBits (P.jointPMF D') P.runTranscript (fun ω ↦ ω.1.1)
        (fun ω ↦ (ω.1.2, ω.2.1)) +
      condMutualInfoRVBits (P.jointPMF D') P.runTranscript (fun ω ↦ ω.1.2)
        (fun ω ↦ (ω.1.1, ω.2.1)) := by rfl

lemma RandCommProtocol.internalIC_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y]
    (P : RandCommProtocol X Y Z) (D' : PMF (X × Y)) : 0 ≤ P.internalIC D' :=
  add_nonneg (condMutualInfoRVBits_nonneg _ _ _ _) (condMutualInfoRVBits_nonneg _ _ _ _)

/-- Lift a deterministic `CommTree` to a zero-randomness `RandCommProtocol`. -/
def RandCommProtocol.ofCommTree {X Y Z : Type*} (T : CommTree X Y Z) :
    RandCommProtocol X Y Z where
  nPub := 1
  nPub_pos := Nat.one_pos
  pubDist := PMF.pure 0
  nAlice := 1
  nAlice_pos := Nat.one_pos
  aliceDist := PMF.pure 0
  nBob := 1
  nBob_pos := Nat.one_pos
  bobDist := PMF.pure 0
  tree := fun _ ↦ T.restrict Prod.fst Prod.fst

lemma RandCommProtocol.ofCommTree_worstCaseCost {X Y Z : Type*} (T : CommTree X Y Z) :
    (RandCommProtocol.ofCommTree T).worstCaseCost = T.depth := by
  change Finset.univ.sup (fun _ : Fin 1 ↦ (T.restrict Prod.fst Prod.fst).depth) = T.depth
  rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide, Finset.sup_singleton,
    CommTree.depth_restrict]

lemma RandCommProtocol.ofCommTree_outputProb {X Y Z : Type*} [DecidableEq Z]
    (T : CommTree X Y Z) (x : X) (y : Y) (z : Z) :
    (RandCommProtocol.ofCommTree T).outputProb x y z = if T.reachLabel x y = z then 1 else 0 := by
  rw [outputProb_eq_sum]
  change ∑ r : Fin 1, ∑ rA : Fin 1, ∑ rB : Fin 1,
      (if (T.restrict Prod.fst Prod.fst).reachLabel (x, rA) (y, rB) = z then
        ((PMF.pure 0) r).toReal * ((PMF.pure 0) rA).toReal * ((PMF.pure 0) rB).toReal
      else 0) = if T.reachLabel x y = z then 1 else 0
  simp only [Fin.sum_univ_one, CommTree.reachLabel_restrict, PMF.pure_apply_self,
    ENNReal.toReal_one, mul_one]

/-- Every two-party partial function on finite inputs admits a `1`-correct deterministic
protocol. -/
lemma exists_correct_protocol_of_finite {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (F : PartialCommFun X Y Z) {p : ℝ} (hp : p ≤ 1) :
    ∃ P : RandCommProtocol X Y Z, P.IsCorrect p F := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  refine ⟨RandCommProtocol.ofCommTree (CommTree.ofFiniteFun (fun x y ↦ F.eval (x, y))), ?_⟩
  intro xy _
  rw [RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_ofFiniteFun]
  simpa using hp

/-! ### Communication and information complexity measures -/

/-- Minimum worst-case communication cost $\mathrm{R}_p(F)$ of a `p`-correct randomized protocol
for `F` (§1, §4.1). -/
def randCC {X Y Z : Type*} (p : ℝ) (F : PartialCommFun X Y Z) : ℕ :=
  sInf {c : ℕ | ∃ P : RandCommProtocol X Y Z, P.IsCorrect p F ∧ P.worstCaseCost ≤ c}

/-- Minimum worst-case communication cost $\mathrm{R}_{p, D}(F)$ of a `(p, D)`-correct randomized
protocol for `F` (§4.1). -/
def distRandCC {X Y Z : Type*} [Fintype X] [Fintype Y] (p : ℝ) (D : PMF (X × Y))
    (F : PartialCommFun X Y Z) : ℕ :=
  sInf {c : ℕ | ∃ P : RandCommProtocol X Y Z, P.IsDistCorrect p D F ∧ P.worstCaseCost ≤ c}

/-- Minimum internal information cost $\mathrm{I}_p^{D'}(F)$ of a `p`-correct protocol (§4.1). -/
def infoComplexity {X Y Z : Type*} [Fintype X] [Fintype Y] (p : ℝ) (D' : PMF (X × Y))
    (F : PartialCommFun X Y Z) : ℝ :=
  sInf {r : ℝ | ∃ P : RandCommProtocol X Y Z, P.IsCorrect p F ∧ P.internalIC D' = r}

/-- Minimum internal information cost $\mathrm{I}_{p, D}^{D'}(F)$ of a `(p, D)`-correct protocol
(§4.1). -/
def distInfoComplexity {X Y Z : Type*} [Fintype X] [Fintype Y] (p : ℝ)
    (D D' : PMF (X × Y)) (F : PartialCommFun X Y Z) : ℝ :=
  sInf {r : ℝ | ∃ P : RandCommProtocol X Y Z, P.IsDistCorrect p D F ∧ P.internalIC D' = r}

lemma randCC_le_of_isCorrect {X Y Z : Type*} {p : ℝ} {F : PartialCommFun X Y Z}
    (P : RandCommProtocol X Y Z) (hP : P.IsCorrect p F) :
    randCC p F ≤ P.worstCaseCost :=
  Nat.sInf_le ⟨P, hP, le_rfl⟩

lemma le_randCC_of_forall {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    {p : ℝ} (hp : p ≤ 1) {F : PartialCommFun X Y Z} {B : ℝ}
    (hB : ∀ P : RandCommProtocol X Y Z, P.IsCorrect p F → B ≤ (P.worstCaseCost : ℝ)) :
    B ≤ (randCC p F : ℝ) := by
  obtain ⟨P₀, hP₀⟩ := exists_correct_protocol_of_finite F hp
  have hne : {c : ℕ | ∃ P : RandCommProtocol X Y Z,
      P.IsCorrect p F ∧ P.worstCaseCost ≤ c}.Nonempty :=
    ⟨P₀.worstCaseCost, P₀, hP₀, le_rfl⟩
  obtain ⟨P, hP, hle⟩ := Nat.sInf_mem hne
  exact (hB P hP).trans (by exact_mod_cast hle)

lemma distRandCC_le_of_isDistCorrect {X Y Z : Type*} [Fintype X] [Fintype Y] {p : ℝ}
    {D : PMF (X × Y)} {F : PartialCommFun X Y Z}
    (P : RandCommProtocol X Y Z) (hP : P.IsDistCorrect p D F) :
    distRandCC p D F ≤ P.worstCaseCost :=
  Nat.sInf_le ⟨P, hP, le_rfl⟩

lemma distInfoComplexity_le_of_isDistCorrect {X Y Z : Type*} [Fintype X] [Fintype Y] {p : ℝ}
    {D D' : PMF (X × Y)} {F : PartialCommFun X Y Z}
    (P : RandCommProtocol X Y Z) (hP : P.IsDistCorrect p D F) :
    distInfoComplexity p D D' F ≤ P.internalIC D' := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro r ⟨P', _, rfl⟩
  exact P'.internalIC_nonneg D'

lemma le_distInfoComplexity_of_forall {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    {p : ℝ} (hp : p ≤ 1) {D D' : PMF (X × Y)} {F : PartialCommFun X Y Z} {B : ℝ}
    (hB : ∀ P : RandCommProtocol X Y Z, P.IsDistCorrect p D F → B ≤ P.internalIC D') :
    B ≤ distInfoComplexity p D D' F := by
  classical
  let P₀ : RandCommProtocol X Y Z :=
    RandCommProtocol.ofCommTree (CommTree.ofFiniteFun fun x y ↦ F.eval (x, y))
  have hdist : P₀.IsDistCorrect p D F := by
    change p ≤ ∑ xy : X × Y, (D xy).toReal * P₀.outputProb xy.1 xy.2 (F.eval xy)
    have h1 : ∀ xy : X × Y, P₀.outputProb xy.1 xy.2 (F.eval xy) = 1 := by
      intro xy
      simp [P₀, RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_ofFiniteFun]
    simp only [h1, mul_one, sum_pmf_toReal]
    exact hp
  refine le_csInf ⟨P₀.internalIC D', P₀, hdist, rfl⟩ ?_
  rintro r ⟨P, hP, rfl⟩
  exact hB P hP

lemma le_distRandCC_of_forall {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    {p : ℝ} (hp : p ≤ 1) {D : PMF (X × Y)} {F : PartialCommFun X Y Z} {B : ℝ}
    (hB : ∀ P : RandCommProtocol X Y Z, P.IsDistCorrect p D F → B ≤ (P.worstCaseCost : ℝ)) :
    B ≤ (distRandCC p D F : ℝ) := by
  classical
  let P₀ : RandCommProtocol X Y Z :=
    RandCommProtocol.ofCommTree (CommTree.ofFiniteFun fun x y ↦ F.eval (x, y))
  have hdist : P₀.IsDistCorrect p D F := by
    change p ≤ ∑ xy : X × Y, (D xy).toReal * P₀.outputProb xy.1 xy.2 (F.eval xy)
    have h1 : ∀ xy : X × Y, P₀.outputProb xy.1 xy.2 (F.eval xy) = 1 := by
      intro xy
      simp [P₀, RandCommProtocol.ofCommTree_outputProb, CommTree.reachLabel_ofFiniteFun]
    simp only [h1, mul_one, sum_pmf_toReal]
    exact hp
  have hne : {c : ℕ | ∃ P : RandCommProtocol X Y Z,
      P.IsDistCorrect p D F ∧ P.worstCaseCost ≤ c}.Nonempty :=
    ⟨P₀.worstCaseCost, P₀, hdist, le_rfl⟩
  obtain ⟨P, hP, hle⟩ := Nat.sInf_mem hne
  exact (hB P hP).trans (by exact_mod_cast hle)

/-! ### Private-coin protocols and rectangle mutual information (§2.2–2.3) -/

/-- A private-coin randomized protocol (no public randomness). -/
structure PrivateCoinProtocol (X Y Z : Type*) where
  /-- Number of Alice's private coin outcomes. -/
  nAlice : ℕ
  /-- Alice's private coin space is nonempty. -/
  nAlice_pos : 0 < nAlice
  /-- Distribution over Alice's private coins. -/
  aliceDist : PMF (Fin nAlice)
  /-- Number of Bob's private coin outcomes. -/
  nBob : ℕ
  /-- Bob's private coin space is nonempty. -/
  nBob_pos : 0 < nBob
  /-- Distribution over Bob's private coins. -/
  bobDist : PMF (Fin nBob)
  /-- Deterministic communication tree on `(X × R_A) × (Y × R_B)`. -/
  tree : CommTree (X × Fin nAlice) (Y × Fin nBob) Z

/-- Alice's factor $\tau_x \in [0, 1]$ for leaf $\tau$ of a private-coin protocol (§2.3). -/
def PrivateCoinProtocol.aliceLeafProb {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (x : X) : ℝ :=
  ∑ rA : Fin P.nAlice,
    Set.indicator (P.tree.leafRegions τ).1 (fun p ↦ (P.aliceDist p.2).toReal) (x, rA)

lemma PrivateCoinProtocol.aliceLeafProb_eq_sum {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (x : X) :
    P.aliceLeafProb τ x =
      ∑ rA : Fin P.nAlice,
        Set.indicator (P.tree.leafRegions τ).1 (fun p ↦ (P.aliceDist p.2).toReal) (x, rA) := by
  rfl

/-- Bob's factor $\tau_y \in [0, 1]$ for leaf $\tau$ of a private-coin protocol (§2.3). -/
def PrivateCoinProtocol.bobLeafProb {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (y : Y) : ℝ :=
  ∑ rB : Fin P.nBob,
    Set.indicator (P.tree.leafRegions τ).2.1 (fun p ↦ (P.bobDist p.2).toReal) (y, rB)

lemma PrivateCoinProtocol.bobLeafProb_eq_sum {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (τ : Fin P.tree.numLeaves) (y : Y) :
    P.bobLeafProb τ y =
      ∑ rB : Fin P.nBob,
        Set.indicator (P.tree.leafRegions τ).2.1 (fun p ↦ (P.bobDist p.2).toReal) (y, rB) := by
  rfl

/-- Transcript distribution of a private-coin protocol on fixed input `(x, y)`. -/
def PrivateCoinProtocol.transcriptDist {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (x : X) (y : Y) : PMF (Fin P.tree.numLeaves) :=
  (pmfProd P.aliceDist P.bobDist).map fun r ↦ P.tree.leafIndex (x, r.1) (y, r.2)

lemma PrivateCoinProtocol.transcriptDist_eq {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (x : X) (y : Y) :
    P.transcriptDist x y =
      (pmfProd P.aliceDist P.bobDist).map fun r ↦ P.tree.leafIndex (x, r.1) (y, r.2) := by rfl

/-- Acceptance probability $\pi_{x, y}$ of a boolean private-coin protocol on `(x, y)` (§2.2). -/
def PrivateCoinProtocol.acceptProb {X Y : Type*} (P : PrivateCoinProtocol X Y Bool)
    (x : X) (y : Y) : ℝ :=
  (((pmfProd P.aliceDist P.bobDist).map fun r ↦ P.tree.reachLabel (x, r.1) (y, r.2)) true).toReal

lemma PrivateCoinProtocol.acceptProb_eq {X Y : Type*} (P : PrivateCoinProtocol X Y Bool)
    (x : X) (y : Y) :
    P.acceptProb x y =
      (((pmfProd P.aliceDist P.bobDist).map fun r ↦
        P.tree.reachLabel (x, r.1) (y, r.2)) true).toReal := by rfl

/-- View a private-coin protocol as a `RandCommProtocol` with trivial public randomness. -/
def PrivateCoinProtocol.toRandCommProtocol {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z) :
    RandCommProtocol X Y Z where
  nPub := 1
  nPub_pos := Nat.one_pos
  pubDist := PMF.pure 0
  nAlice := P.nAlice
  nAlice_pos := P.nAlice_pos
  aliceDist := P.aliceDist
  nBob := P.nBob
  nBob_pos := P.nBob_pos
  bobDist := P.bobDist
  tree := fun _ ↦ P.tree

lemma PrivateCoinProtocol.toRandCommProtocol_acceptProb {X Y : Type*}
    (P : PrivateCoinProtocol X Y Bool) (x : X) (y : Y) :
    P.toRandCommProtocol.acceptProb x y = P.acceptProb x y := by
  rw [RandCommProtocol.acceptProb, RandCommProtocol.outputProb_eq_sum]
  change ∑ r : Fin 1, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
      (if P.tree.reachLabel (x, rA) (y, rB) = true then
        ((PMF.pure 0) r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
      else 0) = P.acceptProb x y
  simp only [Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  simp only [acceptProb, PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr]
  rw [ENNReal.toReal_sum (fun r _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top (pmfProd P.aliceDist P.bobDist) r
    · exact ENNReal.zero_ne_top)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rA _ ↦ Finset.sum_congr rfl fun rB _ ↦ ?_
  by_cases h : P.tree.reachLabel (x, rA) (y, rB) = true
  · simp [h, pmfProd_apply, ENNReal.toReal_mul]
  · simp [h]

/-- Mutual information $\iota_{u, vw}$ between the transcript of `P` and a uniformly random input
from the $1 \times 2$ rectangle `{(u, v), (u, w)}` (§2.2). -/
def PrivateCoinProtocol.rowMutualInfo {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (u : X) (v w : Y) : ℝ :=
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  condMutualInfoRVBits μ
    (fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then w else v, ω.2.2))
    (fun ω ↦ ω.1)
    (fun _ ↦ ())

lemma PrivateCoinProtocol.rowMutualInfo_eq {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (u : X) (v w : Y) :
    P.rowMutualInfo u v w =
      condMutualInfoRVBits (pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist))
        (fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then w else v, ω.2.2))
        (fun ω ↦ ω.1)
        (fun _ ↦ ()) := by rfl

/-- Mutual information $\iota_{vw, u}$ between the transcript of `P` and a uniformly random input
from the $2 \times 1$ rectangle `{(v, u), (w, u)}` (§2.2). -/
def PrivateCoinProtocol.colMutualInfo {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (v w : X) (u : Y) : ℝ :=
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  condMutualInfoRVBits μ
    (fun ω ↦ P.tree.leafIndex (if ω.1 then w else v, ω.2.1) (u, ω.2.2))
    (fun ω ↦ ω.1)
    (fun _ ↦ ())

lemma PrivateCoinProtocol.colMutualInfo_eq {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (v w : X) (u : Y) :
    P.colMutualInfo v w u =
      condMutualInfoRVBits (pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist))
        (fun ω ↦ P.tree.leafIndex (if ω.1 then w else v, ω.2.1) (u, ω.2.2))
        (fun ω ↦ ω.1)
        (fun _ ↦ ()) := by rfl

end Papers.lipics_ccc_2018_9

end
end
