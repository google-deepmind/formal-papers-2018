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

public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import Papers.arxiv_1806_07051.Defs
public import Papers.arxiv_1806_07051.SBox
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of LS/XLS Ciphers and Universal Refutations (`arXiv:1806.07051`)

This module establishes the structural theorems for Algorithm 1 (LS-design), Algorithm 2
(XLS-design / Marvin), and Section 4 (involutive decryption), connects them to `Cslib.Crypto.SPN`
and `TauCeti`'s minimum Hamming distance API, and proves universal refutations of two key claims
in Sections 2.2.2 and 3 that hold independently of the missing figures `perm` and `matrix`.

## Main results

* **SPN bridges & invertibility (Algorithms 1 & 2, `main.tex:116-186`)**:
  * `lsEncryptEquiv_conj_spnNetworkEquiv`, `xlsEncryptEquiv_conj_spnNetworkEquiv`:
    Algorithm 1 and Algorithm 2 are explicitly conjugate to `Cslib.Crypto.SPN.spnNetworkEquiv`.
  * `lsEncryptEquiv_bijective`, `xlsEncryptEquiv_bijective`: bijectivity of LS and XLS ciphers.
  * `card_marvinState`: `Fintype.card MarvinState = 2 ^ 256` (`main.tex:186`).
  * `xlsRound_diff_eq_unkeyed`: key and round constant additions cancel in differential
    propagation (`main.tex:270`).
* **Involutive decryption (Section 4, `main.tex:313-315`)**:
  * `xlsRoundEquiv_symm_of_involutive`, `xlsEncryptEquiv_symm_of_involutive`: when both `S` and
    `L` are involutive, decryption reuses `S` and `L` with inverted `PermuteSets` and reversed
    round constants.
  * `not_involutive_marvinSBoxLayer`: for Marvin's literal Algorithm 3 S-box, the S-box layer is
    not involutive.
* **Branch number & minimum distance (`TauCeti` bridge)**:
  * `linearBranchNumber_eq_hammingMinDist`: the branch number of a binary linear map equals
    `Set.hammingMinDist` of its graph code `{(x, M x)}`.
* **Universal refutations (`main.tex:231-232, 275, 293`)**:
  * `not_commute_matrixLBox_marvinSBox`: for **every** `16 × 16` binary matrix `M` of branch
    number `≥ 3` (in particular branch number `8`), `L ∘ S ≠ S ∘ L`, refuting `main.tex:275`.
  * `xlsCoordPermEquiv_oneBit_blockWeight`, `xlsCoordPermEquiv_blockBranchNumber_eq_two`,
    `xlsCoordPermEquiv_bundleBranchNumber_eq_two`, `marvin_coordPerm_setBranchNumber_eq_two`,
    `marvin_coordPerm_blockBranchNumber_ne_five`: **every** bit/Set coordinate permutation maps a
    1-bit input difference to a 1-block output difference and has exact branch number `2` (never
    `5`), refuting `main.tex:231-232, 293`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1806_07051

/-! ### 1. Cardinality and `Cslib.Crypto.SPN` bridges (Algorithms 1 & 2) -/

/-- Marvin's `4 × 4 × 16` state space has exactly `2 ^ 256` states (`main.tex:138-139, 186`). -/
theorem card_marvinState : Fintype.card MarvinState = 2 ^ 256 := by
  change Fintype.card (Fin 4 → Fin 4 → Fin 16 → ZMod 2) = 2 ^ 256
  simp [ZMod.card]

/-- Additive equivalence identifying an `LSState s l` (`s × l` matrix) with
`Cslib.Crypto.SPN.SPNState l (Fin s → ZMod 2)` (a tuple of `l` column bundles). -/
def lsStateToSPNAddEquiv (s l : ℕ) :
    LSState s l ≃+ Cslib.Crypto.SPN.SPNState l (Fin s → ZMod 2) where
  toFun X c r := X r c
  invFun Y r c := Y c r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Additive equivalence identifying an `XLSState b s l` (`b × s × l` tensor) with
`Cslib.Crypto.SPN.SPNState (b * l) (Fin s → ZMod 2)` (a tuple of `b * l` column bundles). -/
def xlsStateToSPNAddEquiv (b s l : ℕ) :
    XLSState b s l ≃+ Cslib.Crypto.SPN.SPNState (b * l) (Fin s → ZMod 2) where
  toFun X idx r :=
    let p := finProdFinEquiv.symm idx
    X p.1 r p.2
  invFun Y blk r c := Y (finProdFinEquiv (blk, c)) r
  left_inv X := by
    funext blk r c
    simp
  right_inv Y := by
    funext idx r
    exact congrFun (congrArg Y (finProdFinEquiv.apply_symm_apply idx)) r
  map_add' _ _ := rfl

/-- Re-indexes an initial whitening key and list of post-round keys into `(preRoundKeys, finalKey)`
matching `Cslib.Crypto.SPN.spnNetworkEquiv`. -/
def shiftRoundKeys {G : Type*} (initKey : G) (postKeys : List G) : List G × G :=
  match postKeys with
  | [] => ([], initKey)
  | k :: ks =>
    let res := shiftRoundKeys k ks
    (initKey :: res.1, res.2)

private lemma foldl_spn_shift {G : Type*} [AddCommGroup G] (hneg : ∀ x : G, x + x = 0)
    (F : Equiv.Perm G) (initKey : G) (postKeys : List G) :
    postKeys.foldl (fun acc k ↦ acc.trans (F.trans (xorAddEquiv hneg k)))
      (xorAddEquiv hneg initKey) =
    ((shiftRoundKeys initKey postKeys).1.foldl
      (fun acc k ↦ acc.trans ((xorAddEquiv hneg k).trans F)) (Equiv.refl G)).trans
      (xorAddEquiv hneg (shiftRoundKeys initKey postKeys).2) := by
  induction postKeys generalizing initKey with
  | nil =>
    ext x
    rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, shiftRoundKeys]
    have hfold : ∀ (l : List G) (e : Equiv.Perm G) (step : G → Equiv.Perm G),
        l.foldl (fun acc c ↦ acc.trans (step c)) e =
        e.trans (l.foldl (fun acc c ↦ acc.trans (step c)) (Equiv.refl G)) := by
      intro l
      induction l with
      | nil => intro e _; ext x; rfl
      | cons a as iha =>
        intro e step
        simp only [List.foldl_cons]
        rw [iha (e.trans (step a)) step, iha (Equiv.refl G |>.trans (step a)) step]
        ext x
        rfl
    have hlhs :
        ks.foldl (fun acc c ↦ acc.trans (F.trans (xorAddEquiv hneg c)))
          ((xorAddEquiv hneg initKey).trans (F.trans (xorAddEquiv hneg k))) =
        ((xorAddEquiv hneg initKey).trans F).trans
          (ks.foldl (fun acc c ↦ acc.trans (F.trans (xorAddEquiv hneg c)))
            (xorAddEquiv hneg k)) := by
      rw [hfold ks ((xorAddEquiv hneg initKey).trans (F.trans (xorAddEquiv hneg k))),
        hfold ks (xorAddEquiv hneg k)]
      ext x
      rfl
    rw [hlhs, ih k, hfold (shiftRoundKeys k ks).1
      ((Equiv.refl G).trans ((xorAddEquiv hneg initKey).trans F))]
    ext x
    rfl

private lemma spnRounds_eq_foldl {boxes : ℕ} {G : Type*} [AddCommGroup G]
    (hneg : ∀ x : Cslib.Crypto.SPN.SPNState boxes G, x + x = 0)
    (sboxes : Fin boxes → Equiv.Perm G)
    (mixLayer : Equiv.Perm (Cslib.Crypto.SPN.SPNState boxes G))
    (rks : List (Cslib.Crypto.SPN.SPNState boxes G)) :
    Cslib.Crypto.SPN.spnRoundsEquiv sboxes mixLayer rks =
      rks.foldl (fun acc k ↦ acc.trans
        ((xorAddEquiv hneg k).trans
          ((Cslib.Crypto.SPN.spnSubstituteEquiv sboxes).trans mixLayer)))
        (Equiv.refl _) := by
  induction rks with
  | nil => rfl
  | cons k ks ih =>
    rw [Cslib.Crypto.SPN.spnRoundsEquiv_cons, List.foldl_cons]
    have hfold : ∀ (l : List (Cslib.Crypto.SPN.SPNState boxes G))
        (e : Equiv.Perm (Cslib.Crypto.SPN.SPNState boxes G)),
        l.foldl (fun acc c ↦ acc.trans
          ((xorAddEquiv hneg c).trans
            ((Cslib.Crypto.SPN.spnSubstituteEquiv sboxes).trans mixLayer))) e =
        e.trans (l.foldl (fun acc c ↦ acc.trans
          ((xorAddEquiv hneg c).trans
            ((Cslib.Crypto.SPN.spnSubstituteEquiv sboxes).trans mixLayer))) (Equiv.refl _)) := by
      intro l
      induction l with
      | nil => intro e; ext x; rfl
      | cons a as iha =>
        intro e
        simp only [List.foldl_cons]
        rw [iha, iha ((Equiv.refl _).trans _)]
        ext x; rfl
    rw [hfold ks, ← ih]
    ext x
    simp [Cslib.Crypto.SPN.spnRoundEquiv, xorAddEquiv_apply]

/-- **Algorithm 1 (`main.tex:116-135`, ) as a `Cslib.Crypto.SPN` network**:
under the column-bundle isomorphism `lsStateToSPNAddEquiv`, `lsEncryptEquiv` coincides with
`Cslib.Crypto.SPN.spnNetworkEquiv`. -/
theorem lsEncryptEquiv_conj_spnNetworkEquiv {s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K : LSState s l) (roundConsts : List (LSState s l)) :
    let e := lsStateToSPNAddEquiv s l
    let mixLayer : Equiv.Perm (Cslib.Crypto.SPN.SPNState l (Fin s → ZMod 2)) :=
      e.toEquiv.symm.trans ((lsLBoxEquiv (s := s) L).trans e.toEquiv)
    let sched := shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))
    e.toEquiv.symm.trans ((lsEncryptEquiv S L K roundConsts).trans e.toEquiv) =
      Cslib.Crypto.SPN.spnNetworkEquiv (fun _ : Fin l ↦ S) mixLayer sched.1 sched.2 := by
  intro e mixLayer sched
  have hnegSPN : ∀ Y : Cslib.Crypto.SPN.SPNState l (Fin s → ZMod 2), Y + Y = 0 := fun Y ↦ by
    funext c r; exact CharTwo.add_self_eq_zero (Y c r)
  have hconj_fold : ∀ (cs : List (LSState s l)) (acc : Equiv.Perm (LSState s l)),
      e.toEquiv.symm.trans
        ((cs.foldl (fun a C ↦ a.trans (lsRoundEquiv S L K C)) acc).trans e.toEquiv) =
      (cs.map fun C ↦ e (K + C)).foldl
        (fun a k ↦ a.trans (((Cslib.Crypto.SPN.spnSubstituteEquiv (fun _ : Fin l ↦ S)).trans
          mixLayer).trans (xorAddEquiv hnegSPN k)))
        (e.toEquiv.symm.trans (acc.trans e.toEquiv)) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons C cs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 1
      ext Y c r
      simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        lsRoundEquiv_apply, xorAddEquiv_apply, map_add,
        Cslib.Crypto.SPN.spnSubstituteEquiv, mixLayer, lsLBoxEquiv_apply]
      rfl
  rw [lsEncryptEquiv_eq_foldl, hconj_fold]
  have hinit : e.toEquiv.symm.trans ((xorAddEquiv lsState_add_self K).trans e.toEquiv) =
      xorAddEquiv hnegSPN (e K) := by
    ext Y c r
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      xorAddEquiv_apply, map_add]
    rw [show e ((e : LSState s l ≃ _).symm Y) = Y from e.apply_symm_apply Y]
  rw [hinit, foldl_spn_shift hnegSPN
    ((Cslib.Crypto.SPN.spnSubstituteEquiv (fun _ : Fin l ↦ S)).trans mixLayer)]
  rw [Cslib.Crypto.SPN.spnNetworkEquiv, spnRounds_eq_foldl hnegSPN]
  ext Y c r
  simp [xorAddEquiv_apply, sched, map_add]

/-- **Algorithm 2 (`main.tex:158-179`) as a `Cslib.Crypto.SPN` network**:
under the bundle isomorphism `xlsStateToSPNAddEquiv`, `xlsEncryptEquiv` coincides with
`Cslib.Crypto.SPN.spnNetworkEquiv`. -/
theorem xlsEncryptEquiv_conj_spnNetworkEquiv {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K : XLSState b s l)
    (roundConsts : List (XLSState b s l)) :
    let e := xlsStateToSPNAddEquiv b s l
    let mixLayer : Equiv.Perm (Cslib.Crypto.SPN.SPNState (b * l) (Fin s → ZMod 2)) :=
      e.toEquiv.symm.trans ((P.trans (xlsLBoxEquiv (b := b) (s := s) L)).trans e.toEquiv)
    let sched := shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))
    e.toEquiv.symm.trans ((xlsEncryptEquiv S P L K roundConsts).trans e.toEquiv) =
      Cslib.Crypto.SPN.spnNetworkEquiv (fun _ : Fin (b * l) ↦ S) mixLayer sched.1 sched.2 := by
  intro e mixLayer sched
  have hnegSPN : ∀ Y : Cslib.Crypto.SPN.SPNState (b * l) (Fin s → ZMod 2), Y + Y = 0 := fun Y ↦ by
    funext idx r; exact CharTwo.add_self_eq_zero (Y idx r)
  have hconj_fold : ∀ (cs : List (XLSState b s l)) (acc : Equiv.Perm (XLSState b s l)),
      e.toEquiv.symm.trans
        ((cs.foldl (fun a C ↦ a.trans (xlsRoundEquiv S P L K C)) acc).trans e.toEquiv) =
      (cs.map fun C ↦ e (K + C)).foldl
        (fun a k ↦ a.trans (((Cslib.Crypto.SPN.spnSubstituteEquiv (fun _ : Fin (b * l) ↦ S)).trans
          mixLayer).trans (xorAddEquiv hnegSPN k)))
        (e.toEquiv.symm.trans (acc.trans e.toEquiv)) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons C cs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 1
      ext Y idx r
      simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        xlsRoundEquiv_apply, xorAddEquiv_apply, map_add,
        Cslib.Crypto.SPN.spnSubstituteEquiv, mixLayer, xlsLBoxEquiv_apply]
      have hsbox_eq : ∀ Z : XLSState b s l,
          xlsSBoxLayer S Z = e.symm ((Equiv.piCongrRight fun _ ↦ S) (e Z)) := by
        intro Z
        funext blk' r' c'
        change S (xlsBundle Z blk' c') r' = S (e Z (finProdFinEquiv (blk', c'))) r'
        refine congrFun (congrArg S ?_) r'
        funext r''
        change Z blk' r'' c' =
          Z (finProdFinEquiv.symm (finProdFinEquiv (blk', c'))).1 r''
            (finProdFinEquiv.symm (finProdFinEquiv (blk', c'))).2
        rw [finProdFinEquiv.symm_apply_apply]
      change (e (xlsLBoxLayer L (P (xlsSBoxLayer S (acc (e.symm Y))))) + (e K + e C)) idx r =
        (e (xlsLBoxLayer L (P (e.symm ((Equiv.piCongrRight fun _ ↦ S) (e (acc (e.symm Y))))))) +
          (e K + e C)) idx r
      rw [hsbox_eq (acc (e.symm Y))]
  rw [xlsEncryptEquiv_eq_foldl, hconj_fold]
  have hinit : e.toEquiv.symm.trans ((xorAddEquiv xlsState_add_self K).trans e.toEquiv) =
      xorAddEquiv hnegSPN (e K) := by
    ext Y idx r
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      xorAddEquiv_apply, map_add]
    rw [show e ((e : XLSState b s l ≃ _).symm Y) = Y from e.apply_symm_apply Y]
  rw [hinit, foldl_spn_shift hnegSPN
    ((Cslib.Crypto.SPN.spnSubstituteEquiv (fun _ : Fin (b * l) ↦ S)).trans mixLayer)]
  rw [Cslib.Crypto.SPN.spnNetworkEquiv, spnRounds_eq_foldl hnegSPN]
  ext Y idx r
  simp [xorAddEquiv_apply, sched, map_add]

/-- Bijectivity of Algorithm 1 (`lsEncryptEquiv`), inheriting
`Cslib.Crypto.SPN.bijective_spnNetworkEquiv`. -/
theorem lsEncryptEquiv_bijective {s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (L : Equiv.Perm (Fin l → ZMod 2))
    (K : LSState s l) (roundConsts : List (LSState s l)) :
    Function.Bijective (lsEncryptEquiv S L K roundConsts) := by
  let e := lsStateToSPNAddEquiv s l
  have h := lsEncryptEquiv_conj_spnNetworkEquiv S L K roundConsts
  have hbij := Cslib.Crypto.SPN.bijective_spnNetworkEquiv (fun _ : Fin l ↦ S)
    (e.toEquiv.symm.trans ((lsLBoxEquiv (s := s) L).trans e.toEquiv))
    (shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))).1
    (shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))).2
  rw [← h] at hbij
  have hcomp : (lsEncryptEquiv S L K roundConsts : LSState s l → LSState s l) =
      e.toEquiv.symm ∘ ((e.toEquiv.symm.trans
        ((lsEncryptEquiv S L K roundConsts).trans e.toEquiv)) ∘ e.toEquiv) := by
    funext X
    simp
  rw [hcomp]
  exact e.toEquiv.symm.bijective.comp (hbij.comp e.toEquiv.bijective)

/-- Bijectivity of Algorithm 2 (`xlsEncryptEquiv`), inheriting
`Cslib.Crypto.SPN.bijective_spnNetworkEquiv`. -/
theorem xlsEncryptEquiv_bijective {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K : XLSState b s l)
    (roundConsts : List (XLSState b s l)) :
    Function.Bijective (xlsEncryptEquiv S P L K roundConsts) := by
  let e := xlsStateToSPNAddEquiv b s l
  have h := xlsEncryptEquiv_conj_spnNetworkEquiv S P L K roundConsts
  have hbij := Cslib.Crypto.SPN.bijective_spnNetworkEquiv (fun _ : Fin (b * l) ↦ S)
    (e.toEquiv.symm.trans ((P.trans (xlsLBoxEquiv (b := b) (s := s) L)).trans e.toEquiv))
    (shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))).1
    (shiftRoundKeys (e K) (roundConsts.map fun C ↦ e (K + C))).2
  rw [← h] at hbij
  have hcomp : (xlsEncryptEquiv S P L K roundConsts : XLSState b s l → XLSState b s l) =
      e.toEquiv.symm ∘ ((e.toEquiv.symm.trans
        ((xlsEncryptEquiv S P L K roundConsts).trans e.toEquiv)) ∘ e.toEquiv) := by
    funext X
    simp
  rw [hcomp]
  exact e.toEquiv.symm.bijective.comp (hbij.comp e.toEquiv.bijective)

/-- **Key and round-constant cancellation in differentials (`main.tex:270`)**:
XORing the round key `K` and round constant `C` does not alter output differences. -/
theorem xlsRound_diff_eq_unkeyed {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K C X X' : XLSState b s l) :
    xlsRoundEquiv S P L K C X + xlsRoundEquiv S P L K C X' =
      xlsUnkeyedRoundEquiv S P L X + xlsUnkeyedRoundEquiv S P L X' := by
  simp only [xlsRoundEquiv_apply, xlsUnkeyedRoundEquiv_apply]
  have hkc : (K + C) + (K + C) = 0 := xlsState_add_self (K + C)
  calc
    (xlsLBoxLayer L (P (xlsSBoxLayer S X)) + (K + C)) +
        (xlsLBoxLayer L (P (xlsSBoxLayer S X')) + (K + C))
      = (xlsLBoxLayer L (P (xlsSBoxLayer S X)) + xlsLBoxLayer L (P (xlsSBoxLayer S X'))) +
          ((K + C) + (K + C)) := by abel
    _ = xlsLBoxLayer L (P (xlsSBoxLayer S X)) + xlsLBoxLayer L (P (xlsSBoxLayer S X')) := by
          rw [hkc, add_zero]

/-! ### 2. Section 4 decryption theorem (`main.tex:313-315`) and non-involutivity of Marvin -/

/-- **Section 4 involutive single-round decryption (`main.tex:313-315`)**:
when both `S` and `L` are involutive, decrypting a single XLS round reuses `S` and `L` directly
with `P.symm` (the reversed `PermuteSets` permutation). -/
theorem xlsRoundEquiv_symm_of_involutive {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2))
    (hS : Function.Involutive S) (hL : Function.Involutive L)
    (K C Y : XLSState b s l) :
    (xlsRoundEquiv S P L K C).symm Y =
      xlsSBoxLayer S (P.symm (xlsLBoxLayer L (Y + (K + C)))) := by
  have hSsymm : (S.symm : (Fin s → ZMod 2) → (Fin s → ZMod 2)) = S := by
    funext v
    exact S.symm_apply_eq.mpr (hS v).symm
  have hLsymm : (L.symm : (Fin l → ZMod 2) → (Fin l → ZMod 2)) = L := by
    funext v
    exact L.symm_apply_eq.mpr (hL v).symm
  rw [xlsRoundEquiv_symm_apply, hSsymm, hLsymm]

/-- Explicit multi-round XLS decryption: applies single-round inverses in the **reverse order**
of `roundConsts`, followed by the final key whitening `⊕ K` (`main.tex:314-315`). -/
theorem xlsEncryptEquiv_symm {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2)) (K : XLSState b s l)
    (roundConsts : List (XLSState b s l)) :
    (xlsEncryptEquiv S P L K roundConsts).symm =
      (roundConsts.reverse.foldl
        (fun acc C ↦ acc.trans (xlsRoundEquiv S P L K C).symm)
        (Equiv.refl (XLSState b s l))).trans (xorAddEquiv xlsState_add_self K) := by
  have hgen : ∀ (cs : List (XLSState b s l)) (e : Equiv.Perm (XLSState b s l)),
      (cs.foldl (fun acc C ↦ acc.trans (xlsRoundEquiv S P L K C)) e).symm =
      (cs.reverse.foldl (fun acc C ↦ acc.trans (xlsRoundEquiv S P L K C).symm)
        (Equiv.refl _)).trans e.symm := by
    intro cs
    induction cs with
    | nil =>
      intro e
      ext X
      rfl
    | cons C cs ih =>
      intro e
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
      rw [ih (e.trans (xlsRoundEquiv S P L K C))]
      ext X
      rfl
  rw [xlsEncryptEquiv_eq_foldl, hgen roundConsts (xorAddEquiv xlsState_add_self K),
    xorAddEquiv_symm]

/-- **Section 4 involutive multi-round decryption (`main.tex:313-315`)**:
when `S` and `L` are involutive, multi-round XLS decryption applies the same `S` and `L` circuits
with `P.symm` and `roundConsts.reverse`, followed by `⊕ K`. -/
theorem xlsEncryptEquiv_symm_of_involutive {b s l : ℕ}
    (S : Equiv.Perm (Fin s → ZMod 2)) (P : Equiv.Perm (XLSState b s l))
    (L : Equiv.Perm (Fin l → ZMod 2))
    (hS : Function.Involutive S) (hL : Function.Involutive L)
    (K : XLSState b s l) (roundConsts : List (XLSState b s l)) (Y : XLSState b s l) :
    (xlsEncryptEquiv S P L K roundConsts).symm Y =
      roundConsts.reverse.foldl
        (fun st C ↦ xlsSBoxLayer S (P.symm (xlsLBoxLayer L (st + (K + C))))) Y + K := by
  rw [xlsEncryptEquiv_symm]
  have hfold : ∀ (cs : List (XLSState b s l)) (acc : Equiv.Perm (XLSState b s l))
      (X : XLSState b s l),
      (cs.foldl (fun a C ↦ a.trans (xlsRoundEquiv S P L K C).symm) acc) X =
        cs.foldl (fun st C ↦ xlsSBoxLayer S (P.symm (xlsLBoxLayer L (st + (K + C)))))
          (acc X) := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons C cs ih =>
      intro acc X
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      exact xlsRoundEquiv_symm_of_involutive S P L hS hL K C (acc X)
  simp only [Equiv.trans_apply, xorAddEquiv_apply]
  rw [hfold]
  rfl

/-- **Refutation of Section 4 involutivity for Marvin's Algorithm 3 S-box (`main.tex:313`)**:
because Algorithm 3's `marvinSBoxFun` is not involutive (`not_involutive_marvinSBox`), Marvin's
S-box layer on `MarvinState` is not involutive. -/
theorem not_involutive_marvinSBoxLayer :
    ¬ Function.Involutive (xlsSBoxLayer (b := 4) (l := 16) marvinSBoxFun) := by
  intro hinv
  let X : MarvinState := fun blk r c ↦ if blk = 0 ∧ c = 0 then ![0, 0, 1, 1] r else 0
  have hX := hinv X
  have hcol : xlsBundle X 0 0 = ![0, 0, 1, 1] := by
    funext r
    simp [xlsBundle_apply, X]
  have h1 : xlsBundle (xlsSBoxLayer marvinSBoxFun X) 0 0 = marvinSBoxFun ![0, 0, 1, 1] := by
    funext r
    simp [xlsBundle_apply, xlsSBoxLayer_apply, hcol]
  have h2 : xlsBundle (xlsSBoxLayer marvinSBoxFun (xlsSBoxLayer marvinSBoxFun X)) 0 0 =
      marvinSBoxFun (marvinSBoxFun ![0, 0, 1, 1]) := by
    funext r
    simp [xlsBundle_apply, xlsSBoxLayer_apply, h1]
  have heq : marvinSBoxFun (marvinSBoxFun ![0, 0, 1, 1]) = ![0, 0, 1, 1] := by
    rw [← h2, hX, hcol]
  rw [marvinSBoxFun_twice_three] at heq
  exact absurd (congrFun heq 1) (by decide)

/-! ### 3. Branch number as minimum Hamming distance of the graph code (`TauCeti` bridge) -/

/-- The `[2l, l]` binary linear graph code `{(x, M x)}` associated with an `F₂`-linear map
`M : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin l → ZMod 2)`. -/
def graphCode {l : ℕ} (M : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin l → ZMod 2)) :
    Submodule (ZMod 2) (Fin l ⊕ Fin l → ZMod 2) where
  carrier := {v | ∃ x : Fin l → ZMod 2, v = Sum.elim x (M x)}
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    funext i
    cases i <;> simp [map_add]
  zero_mem' := by
    refine ⟨0, ?_⟩
    funext i
    cases i <;> simp
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    funext i
    cases i <;> simp [map_smul]

private lemma hammingNorm_sumElim {l : ℕ} (x y : Fin l → ZMod 2) :
    hammingNorm (Sum.elim x y) = hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

/-- **Coding-theoretic characterization of linear branch number**:
the differential branch number `linearBranchNumber M` equals `Set.hammingMinDist` of the binary
graph code `{(x, M x)}` (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`). -/
theorem linearBranchNumber_eq_hammingMinDist {l : ℕ}
    (M : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin l → ZMod 2)) :
    linearBranchNumber M = (graphCode M : Set (Fin l ⊕ Fin l → ZMod 2)).hammingMinDist := by
  have hcoe : (graphCode M : Set (Fin l ⊕ Fin l → ZMod 2)) =
      ((graphCode M).toAddSubgroup : Set (Fin l ⊕ Fin l → ZMod 2)) := rfl
  rw [hcoe, Set.hammingMinDist_eq_sInf_hammingNorm, linearBranchNumber_eq, branchNumber_eq_sInf]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Sum.elim x (M x), ⟨x, rfl⟩, ?_, hammingNorm_sumElim x (M x)⟩
    intro h0
    apply hx
    funext i
    exact congrFun h0 (Sum.inl i)
  · rintro ⟨v, ⟨x, rfl⟩, hv, rfl⟩
    refine ⟨x, ?_, (hammingNorm_sumElim x (M x)).symm⟩
    intro hx
    apply hv
    rw [hx, map_zero]
    funext i
    cases i <;> rfl

/-! ### 4. Universal refutation of `L ∘ S = S ∘ L` (`main.tex:275`) -/

/-- Every `l × l` binary matrix (`0 < l`) with differential branch number `≥ 3` has at least one
row of Hamming weight `≥ 2`. -/
theorem exists_row_two_ones_of_branchNumber_ge_three {l : ℕ} (hl : 0 < l)
    (M : Matrix (Fin l) (Fin l) (ZMod 2)) (hbn : 3 ≤ linearBranchNumber M.mulVec) :
    ∃ (i₀ c₁ c₂ : Fin l), c₁ ≠ c₂ ∧ M i₀ c₁ = 1 ∧ M i₀ c₂ = 1 := by
  have hcol : ∀ j : Fin l, 2 ≤ (Finset.univ.filter fun i : Fin l ↦ M i j ≠ 0).card := by
    intro j
    let ej : Fin l → ZMod 2 := Pi.single j 1
    have hej_ne : ej ≠ 0 := by
      intro h0
      have h1 := congrFun h0 j
      simp [ej] at h1
    have hbn_le : linearBranchNumber M.mulVec ≤ hammingNorm ej + hammingNorm (M.mulVec ej) := by
      rw [linearBranchNumber_eq]
      exact branchNumber_le hammingNorm M.mulVec hej_ne
    have hnorm_ej : hammingNorm ej = 1 := by
      rw [hammingNorm]
      have hf : (Finset.univ.filter fun k : Fin l ↦ ej k ≠ 0) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ej]
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [hf, Finset.card_singleton]
    have hmul : ∀ i : Fin l, M.mulVec ej i = M i j := by
      intro i
      simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    have hnorm_mul : hammingNorm (M.mulVec ej) =
        (Finset.univ.filter fun i : Fin l ↦ M i j ≠ 0).card := by
      rw [hammingNorm]
      congr 1
      ext i
      simp [hmul i]
    omega
  have hsum_ge : 2 * l ≤ ∑ i : Fin l, (Finset.univ.filter fun j : Fin l ↦ M i j ≠ 0).card := by
    have hswap :
        (∑ i : Fin l, (Finset.univ.filter fun j : Fin l ↦ M i j ≠ 0).card) =
          ∑ j : Fin l, (Finset.univ.filter fun i : Fin l ↦ M i j ≠ 0).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc
      2 * l = ∑ _j : Fin l, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin l, (Finset.univ.filter fun i : Fin l ↦ M i j ≠ 0).card :=
        Finset.sum_le_sum fun j _ ↦ hcol j
  have hex_row : ∃ i₀ : Fin l, 2 ≤ (Finset.univ.filter fun j : Fin l ↦ M i₀ j ≠ 0).card := by
    by_contra hall
    push Not at hall
    have hlt : (∑ i : Fin l, (Finset.univ.filter fun j : Fin l ↦ M i j ≠ 0).card) ≤
        ∑ _i : Fin l, 1 := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  rcases hex_row with ⟨i₀, hi₀⟩
  have hi₀' : 1 < (Finset.univ.filter fun j : Fin l ↦ M i₀ j ≠ 0).card := by omega
  rw [Finset.one_lt_card_iff] at hi₀'
  rcases hi₀' with ⟨c₁, c₂, hc₁, hc₂, hne⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz ↦ by
    fin_cases z
    · exact absurd rfl hz
    · rfl
  exact ⟨i₀, c₁, c₂, hne, hz _ hc₁, hz _ hc₂⟩

/-- If a rowwise binary matrix layer `M` has a row with at least two `1`-entries and commutes with
a columnwise S-box layer `S` fixing `0`, then `S` must be additive (`F₂`-linear). -/
theorem additive_of_commute_matrixLBox_sbox {b s l : ℕ} (hb : 0 < b)
    (M : Matrix (Fin l) (Fin l) (ZMod 2))
    {i₀ c₁ c₂ : Fin l} (hne : c₁ ≠ c₂) (hM1 : M i₀ c₁ = 1) (hM2 : M i₀ c₂ = 1)
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2)) (hS0 : S 0 = 0)
    (hcomm : ∀ X : XLSState b s l,
      xlsMatrixLBoxLayer M (xlsSBoxLayer S X) = xlsSBoxLayer S (xlsMatrixLBoxLayer M X))
    (u v : Fin s → ZMod 2) : S (u + v) = S u + S v := by
  let blk0 : Fin b := ⟨0, hb⟩
  let X : XLSState b s l := fun blk r c ↦
    if blk = blk0 then if c = c₁ then u r else if c = c₂ then v r else 0 else 0
  have hsum_row : ∀ (f : Fin s → Fin l → ZMod 2) (r : Fin s),
      (∀ c, c ≠ c₁ → c ≠ c₂ → f r c = 0) →
      (M.mulVec (f r)) i₀ = f r c₁ + f r c₂ := by
    intro f r hf0
    simp only [Matrix.mulVec, dotProduct]
    have hsubset : (Finset.univ : Finset (Fin l)).sum (fun c ↦ M i₀ c * f r c) =
        ∑ c ∈ ({c₁, c₂} : Finset (Fin l)), M i₀ c * f r c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [hf0 c hc.1 hc.2, mul_zero]
    rw [hsubset, Finset.sum_pair hne, hM1, hM2, one_mul, one_mul]
  have hX_col : ∀ c : Fin l, xlsBundle X blk0 c =
      if c = c₁ then u else if c = c₂ then v else 0 := by
    intro c
    funext r
    by_cases h1 : c = c₁
    · simp [xlsBundle_apply, X, h1]
    · by_cases h2 : c = c₂
      · subst h2; simp [xlsBundle_apply, X, hne.symm]
      · simp [xlsBundle_apply, X, h1, h2]
  have hLHS : ∀ r : Fin s,
      xlsMatrixLBoxLayer M (xlsSBoxLayer S X) blk0 r i₀ = S u r + S v r := by
    intro r
    change (M.mulVec (xlsSBoxLayer S X blk0 r)) i₀ = S u r + S v r
    rw [hsum_row (xlsSBoxLayer S X blk0) r]
    · simp only [xlsSBoxLayer_apply, hX_col, ↓reduceIte, hne.symm]
    · intro c hc1 hc2
      simp only [xlsSBoxLayer_apply, hX_col, hc1, hc2, ↓reduceIte, hS0, Pi.zero_apply]
  have hMX_col : xlsBundle (xlsMatrixLBoxLayer M X) blk0 i₀ = u + v := by
    funext r
    change (M.mulVec (X blk0 r)) i₀ = u r + v r
    rw [hsum_row (X blk0) r]
    · simp [X, hne.symm]
    · intro c hc1 hc2
      simp [X, hc1, hc2]
  have hRHS : ∀ r : Fin s,
      xlsSBoxLayer S (xlsMatrixLBoxLayer M X) blk0 r i₀ = S (u + v) r := by
    intro r
    simp only [xlsSBoxLayer_apply, hMX_col]
  funext r
  have heq := congrFun (congrFun (congrFun (hcomm X) blk0) r) i₀
  rw [hLHS r, hRHS r] at heq
  exact heq.symm

/-- **Universal refutation of `L ∘ S = S ∘ L` (`main.tex:275`)**:
for **every** `16 × 16` binary linear layer `M` of branch number `≥ 3` (in particular every
branch-number-`8` matrix as in `main.tex:252`), the L-box layer and Marvin's Algorithm 3 S-box
layer do **not** commute. -/
theorem not_commute_matrixLBox_marvinSBox (M : Matrix (Fin 16) (Fin 16) (ZMod 2))
    (hbn : 3 ≤ linearBranchNumber M.mulVec) :
    (xlsMatrixLBoxLayer (b := 4) (s := 4) M ∘ xlsSBoxLayer marvinSBoxFun) ≠
      (xlsSBoxLayer marvinSBoxFun ∘ xlsMatrixLBoxLayer (b := 4) (s := 4) M) := by
  intro hcomm
  rcases exists_row_two_ones_of_branchNumber_ge_three (by omega) M hbn with
    ⟨i₀, c₁, c₂, hne, hM1, hM2⟩
  have hadd := additive_of_commute_matrixLBox_sbox (b := 4) (by omega) M hne hM1 hM2
    marvinSBoxFun marvinSBoxFun_zero (fun X ↦ congrFun hcomm X)
    ![0, 1, 0, 0] ![0, 0, 1, 0]
  have hne_add : marvinSBoxFun (![0, 1, 0, 0] + ![0, 0, 1, 0]) ≠
      marvinSBoxFun ![0, 1, 0, 0] + marvinSBoxFun ![0, 0, 1, 0] := by
    decide
  exact hne_add hadd

/-! ### 5. Universal refutation of `PermuteSets` branch number 5 (`main.tex:231-232, 293`) -/

theorem blockWeight_xlsUnitBit {b s l : ℕ} (blk : Fin b) (r : Fin s) (c : Fin l) :
    blockWeight (xlsUnitBit blk r c) = 1 := by
  rw [blockWeight_eq_card]
  have hf : (Finset.univ.filter fun blk' : Fin b ↦ xlsUnitBit blk r c blk' ≠ 0) = {blk} := by
    ext blk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hnb
      apply hne
      funext r' c'
      simp [xlsUnitBit_apply, hnb]
    · rintro rfl h0
      have h1 := congrFun (congrFun h0 r) c
      simp [xlsUnitBit_apply] at h1
  rw [hf, Finset.card_singleton]

theorem bundleWeight_xlsUnitBit {b s l : ℕ} (blk : Fin b) (r : Fin s) (c : Fin l) :
    bundleWeight (xlsUnitBit blk r c) = 1 := by
  rw [bundleWeight_eq_card]
  have hf : (Finset.univ.filter fun p : Fin b × Fin l ↦
      xlsBundle (xlsUnitBit blk r c) p.1 p.2 ≠ 0) = {(blk, c)} := by
    ext ⟨blk', c'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hne
      by_contra hnp
      apply hne
      funext r'
      simp only [xlsBundle_apply, xlsUnitBit_apply, Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨rfl, _, rfl⟩
      exact absurd ⟨rfl, rfl⟩ hnp
    · rintro ⟨rfl, rfl⟩ h0
      have h1 := congrFun h0 r
      simp [xlsBundle_apply, xlsUnitBit_apply] at h1
  rw [hf, Finset.card_singleton]

theorem marvinSetWeight_xlsUnitBit (blk : Fin 4) (r : Fin 4) (c : Fin 16) :
    marvinSetWeight (xlsUnitBit blk r c) = 1 := by
  rw [marvinSetWeight_eq_card]
  let target : Fin 4 × Fin 2 × Fin 8 :=
    (blk, ⟨r.val / 2, by omega⟩, ⟨c.val / 2, by omega⟩)
  have hf : (Finset.univ.filter fun s : Fin 4 × Fin 2 × Fin 8 ↦
      ∃ (dr dc : Fin 2),
        xlsUnitBit blk r c s.1 ⟨2 * s.2.1.val + dr.val, by omega⟩
          ⟨2 * s.2.2.val + dc.val, by omega⟩ ≠ 0) = {target} := by
    ext ⟨blk', half, pair⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      target]
    constructor
    · rintro ⟨dr, dc, hne⟩
      have hcond : blk' = blk ∧
          (⟨2 * half.val + dr.val, by omega⟩ : Fin 4) = r ∧
          (⟨2 * pair.val + dc.val, by omega⟩ : Fin 16) = c := by
        by_contra hnc
        exact hne (by simp [xlsUnitBit_apply, hnc])
      rcases hcond with ⟨rfl, hr, hc⟩
      have hrv : 2 * half.val + dr.val = r.val := congrArg Fin.val hr
      have hcv : 2 * pair.val + dc.val = c.val := congrArg Fin.val hc
      refine ⟨rfl, Fin.ext ?_, Fin.ext ?_⟩ <;> (dsimp; omega)
    · rintro ⟨rfl, hhalf, hpair⟩
      refine ⟨⟨r.val % 2, by omega⟩, ⟨c.val % 2, by omega⟩, ?_⟩
      have hr : (⟨2 * half.val + r.val % 2, by omega⟩ : Fin 4) = r := by
        have hv : half.val = r.val / 2 := congrArg Fin.val hhalf
        exact Fin.ext (by dsimp; omega)
      have hc : (⟨2 * pair.val + c.val % 2, by omega⟩ : Fin 16) = c := by
        have hv : pair.val = c.val / 2 := congrArg Fin.val hpair
        exact Fin.ext (by dsimp; omega)
      simp [xlsUnitBit_apply, hr, hc]
  rw [hf, Finset.card_singleton]

/-- **Universal refutation of 4-block spreading on 1-bit changes (`main.tex:231`)**:
for **every** bit/Set coordinate permutation `π`, changing 1 bit in any block affects **exactly 1**
block after `π` (never `4` blocks). -/
theorem xlsCoordPermEquiv_oneBit_blockWeight {b s l : ℕ}
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) (blk : Fin b) (r : Fin s) (c : Fin l) :
    blockWeight (xlsCoordPermEquiv π (xlsUnitBit blk r c)) = 1 := by
  rw [xlsCoordPermEquiv_xlsUnitBit, blockWeight_xlsUnitBit]

private lemma xlsCoordPermEquiv_zero {b s l : ℕ}
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) :
    xlsCoordPermEquiv π 0 = 0 := by
  funext blk r c
  rw [xlsCoordPermEquiv_apply]
  rfl

private lemma marvinSetWeight_eq_zero_iff (X : MarvinState) :
    marvinSetWeight X = 0 ↔ X = 0 := by
  rw [marvinSetWeight_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext blk r c
    have hs := @h (blk, ⟨r.val / 2, by omega⟩, ⟨c.val / 2, by omega⟩) (Finset.mem_univ _)
    push Not at hs
    have hbit := hs ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩
    have hr : (⟨2 * (r.val / 2) + r.val % 2, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
    have hc : (⟨2 * (c.val / 2) + c.val % 2, by omega⟩ : Fin 16) = c := Fin.ext (by dsimp; omega)
    simpa [hr, hc] using hbit
  · rintro rfl s _
    push Not
    intro dr dc
    rfl

/-- **Universal refutation of `B(PermuteSets, Ξ) = 5` (blocks, `main.tex:232, 293`)**:
every coordinate permutation `π` on a nonempty `XLSState b s l` has exact block branch
number `2`. -/
theorem xlsCoordPermEquiv_blockBranchNumber_eq_two {b s l : ℕ}
    (hb : 0 < b) (hs : 0 < s) (hl : 0 < l)
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) :
    blockBranchNumber (xlsCoordPermEquiv π) = 2 := by
  have : Nontrivial (XLSState b s l) :=
    ⟨⟨xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩, 0, xlsUnitBit_ne_zero _ _ _⟩⟩
  apply le_antisymm
  · calc
      blockBranchNumber (xlsCoordPermEquiv π)
        = branchNumber blockWeight (xlsCoordPermEquiv π) := blockBranchNumber_eq _
      _ ≤ blockWeight (xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩) +
            blockWeight (xlsCoordPermEquiv π (xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩)) :=
          branchNumber_le blockWeight _ (xlsUnitBit_ne_zero _ _ _)
      _ = 1 + 1 := by rw [blockWeight_xlsUnitBit, xlsCoordPermEquiv_oneBit_blockWeight]
      _ = 2 := rfl
  · rw [blockBranchNumber_eq, le_branchNumber_iff]
    intro X hX
    have hw1 : 1 ≤ blockWeight X :=
      Nat.pos_of_ne_zero (mt (blockWeight_eq_zero_iff X).mp hX)
    have hπX : xlsCoordPermEquiv π X ≠ 0 := by
      intro h0
      exact hX ((xlsCoordPermEquiv π).injective (h0.trans (xlsCoordPermEquiv_zero π).symm))
    have hw2 : 1 ≤ blockWeight (xlsCoordPermEquiv π X) :=
      Nat.pos_of_ne_zero (mt (blockWeight_eq_zero_iff _).mp hπX)
    omega

/-- Every coordinate permutation `π` on a nonempty `XLSState b s l` has exact bundle branch
number `2`. -/
theorem xlsCoordPermEquiv_bundleBranchNumber_eq_two {b s l : ℕ}
    (hb : 0 < b) (hs : 0 < s) (hl : 0 < l)
    (π : Equiv.Perm (Fin b × Fin s × Fin l)) :
    bundleBranchNumber (xlsCoordPermEquiv π) = 2 := by
  have : Nontrivial (XLSState b s l) :=
    ⟨⟨xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩, 0, xlsUnitBit_ne_zero _ _ _⟩⟩
  apply le_antisymm
  · calc
      bundleBranchNumber (xlsCoordPermEquiv π)
        = branchNumber bundleWeight (xlsCoordPermEquiv π) := bundleBranchNumber_eq _
      _ ≤ bundleWeight (xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩) +
            bundleWeight (xlsCoordPermEquiv π (xlsUnitBit ⟨0, hb⟩ ⟨0, hs⟩ ⟨0, hl⟩)) :=
          branchNumber_le bundleWeight _ (xlsUnitBit_ne_zero _ _ _)
      _ = 1 + 1 := by
          rw [bundleWeight_xlsUnitBit, xlsCoordPermEquiv_xlsUnitBit, bundleWeight_xlsUnitBit]
      _ = 2 := rfl
  · rw [bundleBranchNumber_eq, le_branchNumber_iff]
    intro X hX
    have hw1 : 1 ≤ bundleWeight X :=
      Nat.pos_of_ne_zero (mt (bundleWeight_eq_zero_iff X).mp hX)
    have hπX : xlsCoordPermEquiv π X ≠ 0 := by
      intro h0
      exact hX ((xlsCoordPermEquiv π).injective (h0.trans (xlsCoordPermEquiv_zero π).symm))
    have hw2 : 1 ≤ bundleWeight (xlsCoordPermEquiv π X) :=
      Nat.pos_of_ne_zero (mt (bundleWeight_eq_zero_iff _).mp hπX)
    omega

/-- Every coordinate permutation `π` on `MarvinState` has exact 4-bit Set branch number `2`. -/
theorem marvin_coordPerm_setBranchNumber_eq_two
    (π : Equiv.Perm (Fin 4 × Fin 4 × Fin 16)) :
    marvinSetBranchNumber (xlsCoordPermEquiv π) = 2 := by
  have : Nontrivial MarvinState :=
    ⟨⟨xlsUnitBit 0 0 0, 0, xlsUnitBit_ne_zero 0 0 0⟩⟩
  apply le_antisymm
  · calc
      marvinSetBranchNumber (xlsCoordPermEquiv π)
        = branchNumber marvinSetWeight (xlsCoordPermEquiv π) := marvinSetBranchNumber_eq _
      _ ≤ marvinSetWeight (xlsUnitBit 0 0 0) +
            marvinSetWeight (xlsCoordPermEquiv π (xlsUnitBit 0 0 0)) :=
          branchNumber_le marvinSetWeight _ (xlsUnitBit_ne_zero 0 0 0)
      _ = 1 + 1 := by
          rw [marvinSetWeight_xlsUnitBit, xlsCoordPermEquiv_xlsUnitBit, marvinSetWeight_xlsUnitBit]
      _ = 2 := rfl
  · rw [marvinSetBranchNumber_eq, le_branchNumber_iff]
    intro X hX
    have hw1 : 1 ≤ marvinSetWeight X :=
      Nat.pos_of_ne_zero (mt (marvinSetWeight_eq_zero_iff X).mp hX)
    have hπX : xlsCoordPermEquiv π X ≠ 0 := by
      intro h0
      exact hX ((xlsCoordPermEquiv π).injective (h0.trans (xlsCoordPermEquiv_zero π).symm))
    have hw2 : 1 ≤ marvinSetWeight (xlsCoordPermEquiv π X) :=
      Nat.pos_of_ne_zero (mt (marvinSetWeight_eq_zero_iff _).mp hπX)
    omega

/-- **Explicit inequality refuting `B(PermuteSets, Ξ) = 5` (`main.tex:232, 293`)**:
for every coordinate permutation `π` on `MarvinState`, its block branch number is not `5`. -/
theorem marvin_coordPerm_blockBranchNumber_ne_five
    (π : Equiv.Perm (Fin 4 × Fin 4 × Fin 16)) :
    blockBranchNumber (xlsCoordPermEquiv π) ≠ 5 := by
  rw [xlsCoordPermEquiv_blockBranchNumber_eq_two (by omega) (by omega) (by omega) π]
  omega

end Papers.arxiv_1806_07051
