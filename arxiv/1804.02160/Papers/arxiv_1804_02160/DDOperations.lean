module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.FBS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# ZDD and TDD Set Operations, Subsetting, Superset Conversion, and Examples (`arXiv:1804.02160`)

This module constructs and verifies all decision-diagram operations used in Nakahata, Kawahara,
and Kasahara (`arXiv:1804.02160`, Sections 2.2–2.3, 3.1, 3.3, and 3.4):

- Apply-like binary ZDD operations `zddApply`, `zddUnion`, `zddInter`, `zddDiff` (`Sec. 3.1`,
  `main.tex:237, 301`) and iterated union `zddUnionList`.
- Subsetting construction `tddSubsetByZDD` (`Sec. 3.3`, `main.tex:375-378`) restricting a TDD
  by a ZDD on positive arcs, together with a leveled width bound.
- TDD-to-ZDD superset construction `tddToSupersetZDD` (`Sec. 3.4`, `main.tex:384-390`) computing
  `{A | ∃ S^± ∈ T.family, MatchesSignedSet A S^±}`.
- Linear-size ZDD `zddSingleVertexForbidden` (`Z_v`, `Sec. 3.4`, `main.tex:395`) representing
  graph partitions with isolated vertex `v`, with `size = m`.
- Concrete witnesses matching Figure 1 (`fig1ZDD`, `main.tex:159-161`) and Figure 2 (`fig2TDD`,
  `main.tex:173-175`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

universe u

/-! ### Apply-Like ZDD Operations (`Sec. 3.1`) -/

section ApplyOps

variable {m : ℕ}

/-- Generic binary ZDD apply construction combining `Z₁` and `Z₂` via a Boolean acceptance
combinator `op : Bool → Bool → Bool`. -/
def zddApply (op : Bool → Bool → Bool) (Z₁ Z₂ : ZDD.{u} m) : ZDD.{u} m :=
  fbsBuildZDD
    (Z₁.root, Z₂.root)
    (fun i st b ↦
      let u₁ := zddStep Z₁ i st.1 b
      let u₂ := zddStep Z₂ i st.2 b
      if i.1 + 1 < m then some (u₁, u₂)
      else if op (decide (u₁ = .top)) (decide (u₂ = .top)) then some (u₁, u₂) else none)
    (op (decide (Z₁.root = .top)) (decide (Z₂.root = .top)))

private theorem fbsRunZDDFrom_apply (op : Bool → Bool → Bool) (Z₁ Z₂ : ZDD.{u} m)
    (A : Finset (Fin m)) :
    ∀ (r k : ℕ), m - k = r → k < m → ∀ (u₁ : DDNode Z₁.Node) (u₂ : DDNode Z₂.Node),
      (fbsRunZDDFrom
        (fun i st b ↦
          let v₁ := zddStep Z₁ i st.1 b
          let v₂ := zddStep Z₂ i st.2 b
          if i.1 + 1 < m then some (v₁, v₂)
          else if op (decide (v₁ = .top)) (decide (v₂ = .top)) then some (v₁, v₂) else none)
        k (u₁, u₂) A).isSome ↔
      op (decide (zddRunFrom Z₁ k u₁ A = .top)) (decide (zddRunFrom Z₂ k u₂ A = .top)) = true := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr hkm u₁ u₂
    rw [fbsRunZDDFrom_of_lt _ hkm, zddRunFrom_of_lt Z₁ hkm, zddRunFrom_of_lt Z₂ hkm]
    dsimp only
    split_ifs with hnext hop
    · exact ih (m - (k + 1)) (by omega) (k + 1) rfl hnext _ _
    · dsimp only
      rw [fbsRunZDDFrom_of_ge _ hnext, zddRunFrom_of_ge Z₁ hnext, zddRunFrom_of_ge Z₂ hnext]
      simp [hop]
    · rw [zddRunFrom_of_ge Z₁ hnext, zddRunFrom_of_ge Z₂ hnext]
      simp [hop]

theorem zddApply_mem_family_iff (op : Bool → Bool → Bool) (Z₁ Z₂ : ZDD.{u} m)
    (A : Finset (Fin m)) :
    A ∈ (zddApply op Z₁ Z₂).family ↔
      (A ∈ Z₁.family ∧ A ∈ Z₂.family ∧ op true true = true) ∨
      (A ∈ Z₁.family ∧ A ∉ Z₂.family ∧ op true false = true) ∨
      (A ∉ Z₁.family ∧ A ∈ Z₂.family ∧ op false true = true) ∨
      (A ∉ Z₁.family ∧ A ∉ Z₂.family ∧ op false false = true) := by
  unfold zddApply
  rw [fbsBuildZDD_mem_family_iff]
  have h1 : (zddRunFrom Z₁ 0 Z₁.root A = .top) ↔ A ∈ Z₁.family := zddRunFrom_root_eq_top_iff Z₁ A
  have h2 : (zddRunFrom Z₂ 0 Z₂.root A = .top) ↔ A ∈ Z₂.family := zddRunFrom_root_eq_top_iff Z₂ A
  have hbool : ∀ (p q : Prop) [Decidable p] [Decidable q],
      op (decide p) (decide q) = true ↔
        (p ∧ q ∧ op true true = true) ∨ (p ∧ ¬q ∧ op true false = true) ∨
        (¬p ∧ q ∧ op false true = true) ∨ (¬p ∧ ¬q ∧ op false false = true) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    rw [fbsRunZDDFrom_apply op Z₁ Z₂ A m 0 rfl hm Z₁.root Z₂.root, hbool, h1, h2]
  · simp only [hm, ↓reduceIte, decide_eq_true_eq]
    rw [zddRunFrom_of_ge Z₁ hm] at h1
    rw [zddRunFrom_of_ge Z₂ hm] at h2
    rw [hbool, h1, h2]

/-- ZDD union `Z₁ ∪ Z₂` (`Sec. 3.4`, `main.tex:396`). -/
def zddUnion (Z₁ Z₂ : ZDD.{u} m) : ZDD.{u} m :=
  zddApply (· || ·) Z₁ Z₂

/-- ZDD intersection `Z₁ ∩ Z₂` (`Sec. 3.1`, `main.tex:237`). -/
def zddInter (Z₁ Z₂ : ZDD.{u} m) : ZDD.{u} m :=
  zddApply (· && ·) Z₁ Z₂

/-- ZDD set difference `Z₁ \ Z₂` (`Sec. 3.1`, `main.tex:301`). -/
def zddDiff (Z₁ Z₂ : ZDD.{u} m) : ZDD.{u} m :=
  zddApply (fun a b ↦ a && !b) Z₁ Z₂

theorem zddUnion_mem_family_iff (Z₁ Z₂ : ZDD.{u} m) (A : Finset (Fin m)) :
    A ∈ (zddUnion Z₁ Z₂).family ↔ A ∈ Z₁.family ∨ A ∈ Z₂.family := by
  rw [zddUnion, zddApply_mem_family_iff]
  by_cases h1 : A ∈ Z₁.family <;> by_cases h2 : A ∈ Z₂.family <;> simp [h1, h2]

theorem zddInter_mem_family_iff (Z₁ Z₂ : ZDD.{u} m) (A : Finset (Fin m)) :
    A ∈ (zddInter Z₁ Z₂).family ↔ A ∈ Z₁.family ∧ A ∈ Z₂.family := by
  rw [zddInter, zddApply_mem_family_iff]
  by_cases h1 : A ∈ Z₁.family <;> by_cases h2 : A ∈ Z₂.family <;> simp [h1, h2]

theorem zddDiff_mem_family_iff (Z₁ Z₂ : ZDD.{u} m) (A : Finset (Fin m)) :
    A ∈ (zddDiff Z₁ Z₂).family ↔ A ∈ Z₁.family ∧ A ∉ Z₂.family := by
  rw [zddDiff, zddApply_mem_family_iff]
  by_cases h1 : A ∈ Z₁.family <;> by_cases h2 : A ∈ Z₂.family <;> simp [h1, h2]

/-- Finite list union of ZDDs starting from a base ZDD `Z₀`. -/
def zddUnionList (Z₀ : ZDD.{u} m) : List (ZDD.{u} m) → ZDD.{u} m
  | [] => Z₀
  | Z :: rest => zddUnionList (zddUnion Z₀ Z) rest

theorem zddUnionList_mem_family_iff (Z₀ : ZDD.{u} m) (Zs : List (ZDD.{u} m))
    (A : Finset (Fin m)) :
    A ∈ (zddUnionList Z₀ Zs).family ↔ A ∈ Z₀.family ∨ ∃ Z ∈ Zs, A ∈ Z.family := by
  induction Zs generalizing Z₀ with
  | nil => simp [zddUnionList]
  | cons Z rest ih =>
    simp only [zddUnionList, ih, zddUnion_mem_family_iff, List.mem_cons]
    constructor
    · rintro ((h0 | hZ) | ⟨W, hW, hAW⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨Z, Or.inl rfl, hZ⟩
      · exact Or.inr ⟨W, Or.inr hW, hAW⟩
    · rintro (h0 | ⟨W, rfl | hW, hAW⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr hAW)
      · exact Or.inr ⟨W, hW, hAW⟩

end ApplyOps

/-! ### Subsetting a TDD by a ZDD (`Sec. 3.3`, `main.tex:375-378`) -/

section Subsetting

variable {m : ℕ}

/-- Subsetting step function synchronizing `Z` on positive arcs with `T`. -/
private def subsetStep (Z : ZDD.{u} m) (T : TDD.{u} m) (i : Fin m)
    (st : DDNode Z.Node × DDNode T.Node) (sg : EdgeSign) :
    Option (DDNode Z.Node × DDNode T.Node) :=
  let uZ := zddStep Z i st.1 (decide (sg = .pos))
  let uT := tddStep T i st.2 sg
  if uZ = .bot ∨ uT = .bot then none
  else if i.1 + 1 < m then some (uZ, uT)
  else if uZ = .top ∧ uT = .top then some (uZ, uT) else none

/-- Subsetting construction (`Sec. 3.3`, `main.tex:375-378`): constructs the TDD representing
`{S^± ∈ T.family | S^+.pos ∈ Z.family}` by synchronizing `Z` on positive arcs with `T`. -/
def tddSubsetByZDD (Z : ZDD.{u} m) (T : TDD.{u} m) : TDD.{u} m :=
  fbsBuildTDD
    (Z.root, T.root)
    (subsetStep Z T)
    (decide (Z.root = .top ∧ T.root = .top))

private theorem fbsRunTDDFrom_subset (Z : ZDD.{u} m) (T : TDD.{u} m) (S : SignedSet (Fin m)) :
    ∀ (r k : ℕ), m - k = r → k < m → ∀ (uZ : DDNode Z.Node) (uT : DDNode T.Node),
      (fbsRunTDDFrom (subsetStep Z T) k (uZ, uT) S).isSome ↔
      zddRunFrom Z k uZ S.pos = .top ∧ tddRunFrom T k uT S = .top := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr hkm uZ uT
    rw [fbsRunTDDFrom_of_lt _ hkm, zddRunFrom_of_lt Z hkm, tddRunFrom_of_lt T hkm]
    dsimp only [subsetStep]
    have hpos : decide (S.signOf ⟨k, hkm⟩ = .pos) = decide (⟨k, hkm⟩ ∈ S.pos) := by
      simp [SignedSet.signOf_eq_pos]
    rw [hpos]
    split_ifs with hbot hnext htop
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rcases hbot with hZb | hTb
      · rw [hZb, zddRunFrom_bot]; intro h; cases h.1
      · rw [hTb, tddRunFrom_bot]; intro h; cases h.2
    · exact ih (m - (k + 1)) (by omega) (k + 1) rfl hnext _ _
    · dsimp only
      rw [fbsRunTDDFrom_of_ge _ hnext, zddRunFrom_of_ge Z hnext, tddRunFrom_of_ge T hnext]
      simp [htop]
    · rw [zddRunFrom_of_ge Z hnext, tddRunFrom_of_ge T hnext]
      simp [htop]

/-- Exact signed-family characterization of `tddSubsetByZDD` (`Sec. 3.3`, `main.tex:375-378`). -/
theorem tddSubsetByZDD_mem_family_iff (Z : ZDD.{u} m) (T : TDD.{u} m)
    (S : SignedSet (Fin m)) :
    S ∈ (tddSubsetByZDD Z T).family ↔ S ∈ T.family ∧ S.pos ∈ Z.family := by
  unfold tddSubsetByZDD
  rw [fbsBuildTDD_mem_family_iff]
  have hZ := zddRunFrom_root_eq_top_iff Z S.pos
  have hT := tddRunFrom_root_eq_top_iff T S
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    rw [fbsRunTDDFrom_subset Z T S m 0 rfl hm Z.root T.root, hZ, hT, and_comm]
  · simp only [hm, ↓reduceIte]
    rw [zddRunFrom_of_ge Z hm] at hZ
    rw [tddRunFrom_of_ge T hm] at hT
    simp [hZ, hT, and_comm]

/-- Width bound for `tddSubsetByZDD` when `Z` and `T` are leveled (every non-terminal child of a
node at level `i` has label `i + 1`, and a non-terminal root has label `0`). -/
theorem tddSubsetByZDD_width_le_of_leveled (Z : ZDD.{u} m) (T : TDD.{u} m)
    (hZroot : ∀ h : 0 < m, ∀ α, Z.root = .nonTerm α → Z.label α = ⟨0, h⟩)
    (hZstep : ∀ α β, (Z.lo α = .nonTerm β ∨ Z.hi α = .nonTerm β) →
      (Z.label β).1 = (Z.label α).1 + 1)
    (hTroot : ∀ h : 0 < m, ∀ α, T.root = .nonTerm α → T.label α = ⟨0, h⟩)
    (hTstep : ∀ α β,
      (T.zeroChild α = .nonTerm β ∨ T.posChild α = .nonTerm β ∨ T.negChild α = .nonTerm β) →
      (T.label β).1 = (T.label α).1 + 1) :
    (tddSubsetByZDD Z T).width ≤ (Z.width + 1) * (T.width + 1) := by
  unfold tddSubsetByZDD
  apply fbsBuildTDD_width_le
  intro i
  let Inv : ℕ → DDNode Z.Node × DDNode T.Node → Prop := fun k st ↦
    (st.1 = .top ∨ ∃ α, st.1 = .nonTerm α ∧ (Z.label α).1 = k) ∧
    (st.2 = .top ∨ ∃ β, st.2 = .nonTerm β ∧ (T.label β).1 = k)
  have hInvStep : ∀ (j : Fin m) (st₀ st : DDNode Z.Node × DDNode T.Node) (sg : EdgeSign),
      (st₀.1 ≠ .bot → st₀.2 ≠ .bot → Inv j.1 st₀) →
      subsetStep Z T j st₀ sg = some st →
      j.1 + 1 < m → Inv (j.1 + 1) st := by
    intro j st₀ st sg hpre hstep hnext
    unfold subsetStep at hstep
    simp only [hnext, ↓reduceIte] at hstep
    by_cases hbot : zddStep Z j st₀.1 (decide (sg = .pos)) = .bot ∨ tddStep T j st₀.2 sg = .bot
    · simp [hbot] at hstep
    · simp only [hbot, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      push Not at hbot
      have hZne : st₀.1 ≠ .bot := fun hb ↦ hbot.1 (by simp [hb])
      have hTne : st₀.2 ≠ .bot := fun hb ↦ hbot.2 (by simp [hb])
      have ⟨hI1, hI2⟩ := hpre hZne hTne
      constructor
      · rcases hI1 with htopZ | ⟨α, hα, hlabα⟩
        · rw [htopZ] at hbot ⊢
          cases hdec : decide (sg = .pos) with
          | true => simp [hdec] at hbot
          | false => left; simp
        · rw [hα] at hbot ⊢
          have hlab : Z.label α = j := Fin.ext hlabα
          simp only [zddStep_nonTerm, hlab, ↓reduceIte] at hbot ⊢
          cases hdec : decide (sg = .pos) with
          | true =>
            simp only [hdec, ↓reduceIte] at hbot ⊢
            cases hch : Z.hi α with
            | bot => exact absurd hch hbot.1
            | top => exact Or.inl rfl
            | nonTerm γ => exact Or.inr ⟨γ, rfl, by rw [hZstep α γ (Or.inr hch), hlabα]⟩
          | false =>
            simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hbot ⊢
            cases hch : Z.lo α with
            | bot => exact absurd hch hbot.1
            | top => exact Or.inl rfl
            | nonTerm γ => exact Or.inr ⟨γ, rfl, by rw [hZstep α γ (Or.inl hch), hlabα]⟩
      · rcases hI2 with htopT | ⟨β, hβ, hlabβ⟩
        · rw [htopT] at hbot ⊢
          cases sg with
          | zero => left; simp
          | pos => simp at hbot
          | neg => simp at hbot
        · rw [hβ] at hbot ⊢
          have hlab : T.label β = j := Fin.ext hlabβ
          simp only [tddStep_nonTerm, hlab, ↓reduceIte] at hbot ⊢
          cases sg with
          | zero =>
            cases hch : T.zeroChild β with
            | bot => exact absurd hch hbot.2
            | top => exact Or.inl rfl
            | nonTerm γ => exact Or.inr ⟨γ, rfl, by rw [hTstep β γ (Or.inl hch), hlabβ]⟩
          | pos =>
            cases hch : T.posChild β with
            | bot => exact absurd hch hbot.2
            | top => exact Or.inl rfl
            | nonTerm γ =>
              exact Or.inr ⟨γ, rfl, by rw [hTstep β γ (Or.inr (Or.inl hch)), hlabβ]⟩
          | neg =>
            cases hch : T.negChild β with
            | bot => exact absurd hch hbot.2
            | top => exact Or.inl rfl
            | nonTerm γ =>
              exact Or.inr ⟨γ, rfl, by rw [hTstep β γ (Or.inr (Or.inr hch)), hlabβ]⟩
  have hInv : ∀ k st, st ∈ fbsLevelTDD (Z.root, T.root) (subsetStep Z T) k →
      k < m → st.1 ≠ .bot → st.2 ≠ .bot → Inv k st := by
    intro k
    induction k with
    | zero =>
      intro st hst h0 hZb hTb
      rw [fbsLevelTDD_zero, Finset.mem_singleton] at hst
      subst hst
      constructor
      · cases h : Z.root with
        | bot => exact absurd h hZb
        | top => exact Or.inl rfl
        | nonTerm α => exact Or.inr ⟨α, rfl, congrArg Fin.val (hZroot h0 α h)⟩
      · cases h : T.root with
        | bot => exact absurd h hTb
        | top => exact Or.inl rfl
        | nonTerm β => exact Or.inr ⟨β, rfl, congrArg Fin.val (hTroot h0 β h)⟩
    | succ k ih =>
      intro st hst hk1 _ _
      have hk : k < m := by omega
      rcases (mem_fbsLevelTDD_succ_iff hk).mp hst with ⟨st₀, hst₀, sg, hsg⟩
      exact hInvStep ⟨k, hk⟩ st₀ st sg (ih st₀ hst₀ hk) hsg hk1
  let domZ : Finset (DDNode Z.Node) := insert .top ((Z.levelNodes i).image DDNode.nonTerm)
  let domT : Finset (DDNode T.Node) := insert .top ((T.levelNodes i).image DDNode.nonTerm)
  by_cases h0 : i.1 = 0 ∧ (Z.root = .bot ∨ T.root = .bot)
  · have hcard : (fbsLevelTDD (Z.root, T.root) (subsetStep Z T) i.1).card = 1 := by
      rw [h0.1, fbsLevelTDD_zero, Finset.card_singleton]
    rw [hcard]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · have hsub : fbsLevelTDD (Z.root, T.root) (subsetStep Z T) i.1 ⊆ domZ ×ˢ domT := by
      intro st hst
      have hne : st.1 ≠ .bot ∧ st.2 ≠ .bot := by
        cases hi0 : i.1 with
        | zero =>
          rw [hi0, fbsLevelTDD_zero, Finset.mem_singleton] at hst
          subst hst
          push Not at h0
          exact h0 hi0
        | succ k =>
          have hk : k < m := by omega
          rw [hi0] at hst
          rcases (mem_fbsLevelTDD_succ_iff hk).mp hst with ⟨st₀, _, sg, hsg⟩
          unfold subsetStep at hsg
          dsimp only at hsg
          by_cases hbot :
              zddStep Z ⟨k, hk⟩ st₀.1 (decide (sg = .pos)) = .bot ∨
              tddStep T ⟨k, hk⟩ st₀.2 sg = .bot
          · simp [hbot] at hsg
          · simp only [hbot, ↓reduceIte] at hsg
            split_ifs at hsg with hlt htop
            · injection hsg with heq; subst heq; push Not at hbot; exact hbot
            · injection hsg with heq; subst heq; push Not at hbot; exact hbot
      have ⟨h1, h2⟩ := hInv i.1 st hst i.2 hne.1 hne.2
      rw [Finset.mem_product]
      constructor
      · rcases h1 with htop | ⟨α, hα, hlab⟩
        · rw [htop]; exact Finset.mem_insert_self _ _
        · rw [hα]; apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨α, ZDD.mem_levelNodes.mpr (Fin.ext hlab), rfl⟩
      · rcases h2 with htop | ⟨β, hβ, hlab⟩
        · rw [htop]; exact Finset.mem_insert_self _ _
        · rw [hβ]; apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨β, TDD.mem_levelNodes.mpr (Fin.ext hlab), rfl⟩
    calc
      (fbsLevelTDD _ _ i.1).card ≤ (domZ ×ˢ domT).card := Finset.card_le_card hsub
      _ = domZ.card * domT.card := Finset.card_product _ _
      _ ≤ ((Z.levelNodes i).card + 1) * ((T.levelNodes i).card + 1) := by
        have h1 : domZ.card ≤ (Z.levelNodes i).card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        have h2 : domT.card ≤ (T.levelNodes i).card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        exact Nat.mul_le_mul h1 h2
      _ ≤ (Z.width + 1) * (T.width + 1) :=
        Nat.mul_le_mul (Nat.add_le_add_right (Z.card_levelNodes_le_width i) 1)
          (Nat.add_le_add_right (T.card_levelNodes_le_width i) 1)

end Subsetting

/-! ### TDD-to-ZDD Superset Construction (`Sec. 3.4`, `main.tex:384-390`) -/

section SupersetZDD

variable {m : ℕ}

/-- Powerset transition of active TDD nodes when advancing across variable `i` on bit `b`:
- `b = false` (`i ∉ A`): compatible with ZERO-arcs and NEG-arcs.
- `b = true` (`i ∈ A`): compatible with ZERO-arcs and POS-arcs. -/
def tddSupersetStep (T : TDD.{u} m) (i : Fin m)
    (Q : Finset (DDNode T.Node)) (b : Bool) : Finset (DDNode T.Node) :=
  (Q.biUnion fun q ↦
    if b then {tddStep T i q .zero, tddStep T i q .pos}
    else {tddStep T i q .zero, tddStep T i q .neg}).erase .bot

/-- Multi-step execution of `tddSupersetStep` from level `k` to `m`. -/
def tddSupersetRunFrom (T : TDD.{u} m) (k : ℕ)
    (Q : Finset (DDNode T.Node)) (A : Finset (Fin m)) : Finset (DDNode T.Node) :=
  if h : k < m then
    tddSupersetRunFrom T (k + 1) (tddSupersetStep T ⟨k, h⟩ Q (decide (⟨k, h⟩ ∈ A))) A
  else Q
termination_by m - k

/-- Exact characterization of `tddSupersetRunFrom`: `.top` is reached iff some `q ∈ Q` accepts a
signed set matched by `A` on variables `≥ k`. -/
theorem top_mem_tddSupersetRunFrom_iff (T : TDD.{u} m) :
    ∀ (r k : ℕ), m - k = r → ∀ (Q : Finset (DDNode T.Node)) (A : Finset (Fin m)),
      (∀ q ∈ Q, TDDNodeAtLeast T k q) →
      (.top ∈ tddSupersetRunFrom T k Q A ↔
        ∃ q ∈ Q, ∃ S : SignedSet (Fin m),
          (∀ j ∈ S.abs, k ≤ j.1) ∧ T.AcceptPath q S ∧
          (∀ j ∈ S.pos, j ∈ A) ∧ (∀ j ∈ S.neg, j ∉ A)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr Q A hQ
    rw [tddSupersetRunFrom]
    split_ifs with hk
    · set i : Fin m := ⟨k, hk⟩
      have hQ' : ∀ q' ∈ tddSupersetStep T i Q (decide (i ∈ A)), TDDNodeAtLeast T (k + 1) q' := by
        intro q' hq'
        rw [tddSupersetStep, Finset.mem_erase, Finset.mem_biUnion] at hq'
        rcases hq'.2 with ⟨q, hqQ, hmem⟩
        have hqk : TDDNodeAtLeast T i.1 q := hQ q hqQ
        split_ifs at hmem with hiA
        · rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact tddNodeAtLeast_step T hqk
          · rw [Finset.mem_singleton] at hmem'
            exact hmem' ▸ tddNodeAtLeast_step T hqk
        · rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact tddNodeAtLeast_step T hqk
          · rw [Finset.mem_singleton] at hmem'
            exact hmem' ▸ tddNodeAtLeast_step T hqk
      rw [ih (m - (k + 1)) (by omega) (k + 1) rfl _ A hQ']
      constructor
      · rintro ⟨q', hq', S', hS'ge, hacc', hpos', hneg'⟩
        rw [tddSupersetStep, Finset.mem_erase, Finset.mem_biUnion] at hq'
        rcases hq' with ⟨hq'ne, q, hqQ, hmem⟩
        have hi_not_abs : i ∉ S'.abs := fun h ↦ by
          have h1 : k + 1 ≤ k := hS'ge i h
          omega
        have hi_not_pos : i ∉ S'.pos := fun h ↦ hi_not_abs (SignedSet.mem_abs.mpr (Or.inl h))
        have hi_not_neg : i ∉ S'.neg := fun h ↦ hi_not_abs (SignedSet.mem_abs.mpr (Or.inr h))
        have lift_zero : q' = tddStep T i q .zero → T.AcceptPath q S' := by
          intro hq'eq
          rw [hq'eq] at hacc'
          cases q with
          | bot => simp [TDD.acceptPath_bot_iff] at hacc'
          | top => simpa using hacc'
          | nonTerm α =>
            rw [tddStep_nonTerm] at hacc'
            split_ifs at hacc' with hlab
            · exact .zero α S' hacc'
            · exact hacc'
        have lift_pos : q' = tddStep T i q .pos →
            T.AcceptPath q (S'.insertPos i hi_not_neg) := by
          intro hq'eq
          rw [hq'eq] at hacc' hq'ne
          cases q with
          | bot => simp at hq'ne
          | top => simp at hq'ne
          | nonTerm α =>
            rw [tddStep_nonTerm] at hacc' hq'ne
            split_ifs at hacc' hq'ne with hlab
            · have heq : S'.insertPos i hi_not_neg =
                  S'.insertPos (T.label α) (hlab.symm ▸ hi_not_neg) := by
                ext j <;> simp [hlab]
              rw [heq]
              exact .pos α S' (hlab.symm ▸ hi_not_neg) hacc'
            · exact absurd rfl hq'ne
        have lift_neg : q' = tddStep T i q .neg →
            T.AcceptPath q (S'.insertNeg i hi_not_pos) := by
          intro hq'eq
          rw [hq'eq] at hacc' hq'ne
          cases q with
          | bot => simp at hq'ne
          | top => simp at hq'ne
          | nonTerm α =>
            rw [tddStep_nonTerm] at hacc' hq'ne
            split_ifs at hacc' hq'ne with hlab
            · have heq : S'.insertNeg i hi_not_pos =
                  S'.insertNeg (T.label α) (hlab.symm ▸ hi_not_pos) := by
                ext j <;> simp [hlab]
              rw [heq]
              exact .neg α S' (hlab.symm ▸ hi_not_pos) hacc'
            · exact absurd rfl hq'ne
        by_cases hiA : i ∈ A
        · simp only [hiA, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hq'eq | hq'eq
          · exact ⟨q, hqQ, S', fun j hj ↦ Nat.le_of_succ_le (hS'ge j hj),
              lift_zero hq'eq, hpos', hneg'⟩
          · refine ⟨q, hqQ, S'.insertPos i hi_not_neg, ?_, lift_pos hq'eq, ?_, ?_⟩
            · intro j hj
              rw [SignedSet.mem_abs, SignedSet.pos_insertPos, SignedSet.neg_insertPos,
                Finset.mem_insert] at hj
              rcases hj with (rfl | hj) | hj
              · exact le_rfl
              · exact Nat.le_of_succ_le (hS'ge j (SignedSet.mem_abs.mpr (Or.inl hj)))
              · exact Nat.le_of_succ_le (hS'ge j (SignedSet.mem_abs.mpr (Or.inr hj)))
            · intro j hj
              rw [SignedSet.pos_insertPos] at hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hiA
              · exact hpos' j hj'
            · intro j hj
              rw [SignedSet.neg_insertPos] at hj
              exact hneg' j hj
        · simp only [hiA, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with hq'eq | hq'eq
          · exact ⟨q, hqQ, S', fun j hj ↦ Nat.le_of_succ_le (hS'ge j hj),
              lift_zero hq'eq, hpos', hneg'⟩
          · refine ⟨q, hqQ, S'.insertNeg i hi_not_pos, ?_, lift_neg hq'eq, ?_, ?_⟩
            · intro j hj
              rw [SignedSet.mem_abs, SignedSet.pos_insertNeg, SignedSet.neg_insertNeg,
                Finset.mem_insert] at hj
              rcases hj with hj | (rfl | hj)
              · exact Nat.le_of_succ_le (hS'ge j (SignedSet.mem_abs.mpr (Or.inl hj)))
              · exact le_rfl
              · exact Nat.le_of_succ_le (hS'ge j (SignedSet.mem_abs.mpr (Or.inr hj)))
            · intro j hj
              rw [SignedSet.pos_insertNeg] at hj
              exact hpos' j hj
            · intro j hj
              rw [SignedSet.neg_insertNeg] at hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hiA
              · exact hneg' j hj'
      · rintro ⟨q, hqQ, S, hSge, hacc, hpos, hneg⟩
        have hnotbot : ∀ q', T.AcceptPath q' (S.erase i) → q' ≠ .bot := fun q' h hb ↦ by
          rw [hb, TDD.acceptPath_bot_iff] at h; exact h
        have hnotbotS : ∀ q', T.AcceptPath q' S → q' ≠ .bot := fun q' h hb ↦ by
          rw [hb, TDD.acceptPath_bot_iff] at h; exact h
        have hSge_erase : ∀ j ∈ (S.erase i).abs, k + 1 ≤ j.1 := by
          intro j hj
          rw [SignedSet.mem_abs, SignedSet.pos_erase, SignedSet.neg_erase,
            Finset.mem_erase, Finset.mem_erase] at hj
          rcases hj with ⟨hne, hjp⟩ | ⟨hne, hjn⟩
          · have := hSge j (SignedSet.mem_abs.mpr (Or.inl hjp))
            have : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
            omega
          · have := hSge j (SignedSet.mem_abs.mpr (Or.inr hjn))
            have : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
            omega
        cases hsg : S.signOf i with
        | zero =>
          have hi_not : i ∉ S.abs := SignedSet.signOf_eq_zero.mp hsg
          have hSge' : ∀ j ∈ S.abs, k + 1 ≤ j.1 := by
            intro j hj
            have := hSge j hj
            have hne : j ≠ i := fun h ↦ hi_not (h ▸ hj)
            have : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
            omega
          have hacc' : T.AcceptPath (tddStep T i q .zero) S := by
            cases q with
            | bot => rw [TDD.acceptPath_bot_iff] at hacc; exact False.elim hacc
            | top => simpa using hacc
            | nonTerm α =>
              rw [tddStep_nonTerm]
              split_ifs with hlab
              · rw [TDD.acceptPath_nonTerm_iff, hlab] at hacc
                have hp : i ∉ S.pos := fun h ↦ hi_not (SignedSet.mem_abs.mpr (Or.inl h))
                have hn : i ∉ S.neg := fun h ↦ hi_not (SignedSet.mem_abs.mpr (Or.inr h))
                rcases hacc with ⟨_, hz⟩ | ⟨h', _⟩ | ⟨h', _⟩
                · exact hz
                · exact absurd h' hp
                · exact absurd h' hn
              · exact hacc
          refine ⟨tddStep T i q .zero, ?_, S, hSge', hacc', hpos, hneg⟩
          rw [tddSupersetStep, Finset.mem_erase, Finset.mem_biUnion]
          refine ⟨hnotbotS _ hacc', q, hqQ, ?_⟩
          split_ifs <;> simp
        | pos =>
          have hip : i ∈ S.pos := SignedSet.signOf_eq_pos.mp hsg
          have hiA : i ∈ A := hpos i hip
          have hacc' : T.AcceptPath (tddStep T i q .pos) (S.erase i) := by
            cases q with
            | bot => rw [TDD.acceptPath_bot_iff] at hacc; exact False.elim hacc
            | top =>
              rw [TDD.acceptPath_top_iff] at hacc
              exact absurd (by rw [← hacc]; exact hip : i ∈ (∅ : SignedSet (Fin m)).pos)
                (Finset.notMem_empty i)
            | nonTerm α =>
              rw [tddStep_nonTerm]
              split_ifs with hlab
              · rw [TDD.acceptPath_nonTerm_iff, hlab] at hacc
                have habs : i ∈ S.abs := SignedSet.mem_abs.mpr (Or.inl hip)
                have hnotn : i ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hip
                rcases hacc with ⟨h1, _⟩ | ⟨_, hp'⟩ | ⟨h1, _⟩
                · exact absurd habs h1
                · exact hp'
                · exact absurd h1 hnotn
              · exfalso
                have hle := T.label_le_of_acceptPath hacc i (SignedSet.mem_abs.mpr (Or.inl hip))
                rw [fullLabel_nonTerm, WithTop.coe_le_coe] at hle
                have h1 : (T.label α).1 ≤ k := hle
                have h2 : k ≤ (T.label α).1 :=
                  (tddNodeAtLeast_nonTerm_iff T k α).mp (hQ (.nonTerm α) hqQ)
                exact hlab (Fin.ext (le_antisymm h1 h2))
          refine ⟨tddStep T i q .pos, ?_, S.erase i, hSge_erase, hacc',
            fun j hj ↦ hpos j (Finset.mem_of_mem_erase (by rwa [SignedSet.pos_erase] at hj)),
            fun j hj ↦ hneg j (Finset.mem_of_mem_erase (by rwa [SignedSet.neg_erase] at hj))⟩
          rw [tddSupersetStep, Finset.mem_erase, Finset.mem_biUnion]
          exact ⟨hnotbot _ hacc', q, hqQ, by simp [hiA]⟩
        | neg =>
          have hin : i ∈ S.neg := SignedSet.signOf_eq_neg.mp hsg
          have hiA : i ∉ A := hneg i hin
          have hacc' : T.AcceptPath (tddStep T i q .neg) (S.erase i) := by
            cases q with
            | bot => rw [TDD.acceptPath_bot_iff] at hacc; exact False.elim hacc
            | top =>
              rw [TDD.acceptPath_top_iff] at hacc
              exact absurd (by rw [← hacc]; exact hin : i ∈ (∅ : SignedSet (Fin m)).neg)
                (Finset.notMem_empty i)
            | nonTerm α =>
              rw [tddStep_nonTerm]
              split_ifs with hlab
              · rw [TDD.acceptPath_nonTerm_iff, hlab] at hacc
                have habs : i ∈ S.abs := SignedSet.mem_abs.mpr (Or.inr hin)
                have hnotp : i ∉ S.pos := Finset.disjoint_right.mp S.disjoint_pos_neg hin
                rcases hacc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hn'⟩
                · exact absurd habs h1
                · exact absurd h1 hnotp
                · exact hn'
              · exfalso
                have hle := T.label_le_of_acceptPath hacc i (SignedSet.mem_abs.mpr (Or.inr hin))
                rw [fullLabel_nonTerm, WithTop.coe_le_coe] at hle
                have h1 : (T.label α).1 ≤ k := hle
                have h2 : k ≤ (T.label α).1 :=
                  (tddNodeAtLeast_nonTerm_iff T k α).mp (hQ (.nonTerm α) hqQ)
                exact hlab (Fin.ext (le_antisymm h1 h2))
          refine ⟨tddStep T i q .neg, ?_, S.erase i, hSge_erase, hacc',
            fun j hj ↦ hpos j (Finset.mem_of_mem_erase (by rwa [SignedSet.pos_erase] at hj)),
            fun j hj ↦ hneg j (Finset.mem_of_mem_erase (by rwa [SignedSet.neg_erase] at hj))⟩
          rw [tddSupersetStep, Finset.mem_erase, Finset.mem_biUnion]
          exact ⟨hnotbot _ hacc', q, hqQ, by simp [hiA]⟩
    · constructor
      · intro htop
        refine ⟨.top, htop, ∅, ?_, .top, ?_, ?_⟩
        · intro j hj; simp at hj
        · intro j hj; simp at hj
        · intro j hj; simp at hj
      · rintro ⟨q, hqQ, S, _, hacc, _, _⟩
        cases q with
        | bot => rw [TDD.acceptPath_bot_iff] at hacc; exact False.elim hacc
        | top => exact hqQ
        | nonTerm α =>
          have h2 : k ≤ (T.label α).1 :=
            (tddNodeAtLeast_nonTerm_iff T k α).mp (hQ (.nonTerm α) hqQ)
          have := (T.label α).2; omega

/-- Construct the ZDD `Z_{𝒮^↑}` from a TDD `T` (`Sec. 3.4`, `main.tex:384-390`) representing all
sets `A` matching at least one signed set `S^± ∈ T.family`. -/
def tddToSupersetZDD (T : TDD.{u} m) : ZDD.{u} m :=
  fbsBuildZDD
    (if T.root = .bot then ∅ else {T.root})
    (fun i Q b ↦
      let Q' := tddSupersetStep T i Q b
      if Q' = ∅ then none
      else if i.1 + 1 < m then some Q'
      else if .top ∈ Q' then some Q' else none)
    (decide (T.root = .top))

private theorem tddSupersetRunFrom_empty (T : TDD.{u} m) (A : Finset (Fin m)) :
    ∀ k, tddSupersetRunFrom T k ∅ A = ∅ := by
  intro k
  induction hrem : m - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rw [tddSupersetRunFrom]
    split_ifs with hkm
    · simp only [tddSupersetStep, Finset.biUnion_empty, Finset.erase_empty]
      exact ih (m - (k + 1)) (by omega) (k + 1) rfl
    · rfl

private theorem fbsRunZDDFrom_superset (T : TDD.{u} m) (A : Finset (Fin m)) :
    ∀ (r k : ℕ), m - k = r → k < m → ∀ (Q : Finset (DDNode T.Node)),
      (fbsRunZDDFrom
        (fun i Q b ↦
          let Q' := tddSupersetStep T i Q b
          if Q' = ∅ then none
          else if i.1 + 1 < m then some Q'
          else if .top ∈ Q' then some Q' else none)
        k Q A).isSome ↔
      .top ∈ tddSupersetRunFrom T k Q A := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr hkm Q
    rw [fbsRunZDDFrom_of_lt _ hkm, tddSupersetRunFrom]
    simp only [hkm, ↓reduceDIte]
    split_ifs with hemp hnext htop
    · rw [hemp, tddSupersetRunFrom_empty]
      simp
    · exact ih (m - (k + 1)) (by omega) (k + 1) rfl hnext _
    · dsimp only
      rw [fbsRunZDDFrom_of_ge _ hnext, tddSupersetRunFrom]
      simp [hnext, htop]
    · rw [tddSupersetRunFrom]
      simp [hnext, htop]

/-- Exact family characterization of `tddToSupersetZDD` (`Eq. (4)`, `main.tex:384-390`):
`A ∈ (tddToSupersetZDD T).family ↔ ∃ S ∈ T.family, MatchesSignedSet A S`. -/
theorem tddToSupersetZDD_mem_family_iff (T : TDD.{u} m) (A : Finset (Fin m)) :
    A ∈ (tddToSupersetZDD T).family ↔ ∃ S ∈ T.family, MatchesSignedSet A S := by
  unfold tddToSupersetZDD
  rw [fbsBuildZDD_mem_family_iff]
  have hQ0 : ∀ q ∈ (if T.root = .bot then (∅ : Finset (DDNode T.Node)) else {T.root}),
      TDDNodeAtLeast T 0 q := fun q _ ↦ tddNodeAtLeast_zero T q
  have htop := top_mem_tddSupersetRunFrom_iff T m 0 rfl
    (if T.root = .bot then ∅ else {T.root}) A hQ0
  have hmatch_iff :
      (∃ q ∈ (if T.root = .bot then (∅ : Finset (DDNode T.Node)) else {T.root}),
        ∃ S : SignedSet (Fin m),
          (∀ j ∈ S.abs, 0 ≤ j.1) ∧ T.AcceptPath q S ∧
          (∀ j ∈ S.pos, j ∈ A) ∧ (∀ j ∈ S.neg, j ∉ A)) ↔
      ∃ S ∈ T.family, MatchesSignedSet A S := by
    split_ifs with hbot
    · simp only [Finset.notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨S, hS, _⟩
      rw [TDD.mem_family_iff, hbot, TDD.acceptPath_bot_iff] at hS
      exact hS
    · constructor
      · rintro ⟨q, hq, S, _, hacc, hpos, hneg⟩
        rw [Finset.mem_singleton] at hq
        subst hq
        refine ⟨S, TDD.mem_family_iff.mpr hacc,
          matchesSignedSet_iff.mpr ⟨fun j hj ↦ hpos j hj, ?_⟩⟩
        rw [Finset.disjoint_left]
        exact hneg
      · rintro ⟨S, hS, hmatch⟩
        rw [matchesSignedSet_iff] at hmatch
        exact ⟨T.root, Finset.mem_singleton_self _, S, fun _ _ ↦ Nat.zero_le _,
          TDD.mem_family_iff.mp hS,
          fun j hj ↦ hmatch.1 hj, Finset.disjoint_left.mp hmatch.2⟩
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    rw [fbsRunZDDFrom_superset T A m 0 rfl hm, htop, hmatch_iff]
  · simp only [hm, ↓reduceIte, decide_eq_true_eq]
    rw [tddSupersetRunFrom] at htop
    simp only [hm, ↓reduceDIte] at htop
    have hroot : (T.root = .top) ↔
        .top ∈ (if T.root = .bot then (∅ : Finset (DDNode T.Node)) else {T.root}) := by
      cases T.root <;> simp
    rw [hroot, htop, hmatch_iff]

end SupersetZDD

/-! ### Linear-Size ZDD `Z_v` for Isolated Vertex `v` (`Sec. 3.4`, `main.tex:392-396`) -/

section SingleVertexZDD

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- Linear-chain ZDD `Z_v` (`Sec. 3.4`, `main.tex:395`) representing all edge subsets avoiding
all edges incident to vertex `v`. -/
@[expose] def zddSingleVertexForbidden {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (v : V) : ZDD.{0} m where
  Node := Fin m
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label := id
  lo i := if h : i.1 + 1 < m then .nonTerm ⟨i.1 + 1, h⟩ else .top
  hi i :=
    if v ∈ edgeAt edgeOrder i then .bot
    else if h : i.1 + 1 < m then .nonTerm ⟨i.1 + 1, h⟩ else .top
  root := if h : 0 < m then .nonTerm ⟨0, h⟩ else .top
  lo_lt i := by
    dsimp only [id_eq]
    split_ifs with h
    · rw [fullLabel_nonTerm, WithTop.coe_lt_coe]
      exact Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    · simp
  hi_lt i := by
    dsimp only [id_eq]
    split_ifs with hv h
    · simp
    · rw [fullLabel_nonTerm, WithTop.coe_lt_coe]
      exact Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    · simp

/-- Exact size `|Z_v| = m` (hence `O(m)`, `main.tex:395`). -/
theorem zddSingleVertexForbidden_size {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (v : V) :
    (zddSingleVertexForbidden edgeOrder v).size = m := by
  rw [ZDD.size_eq_card]
  exact Fintype.card_fin m

private theorem zddSingleVertexForbidden_acceptPath_iff {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (v : V) :
    ∀ (r : ℕ) (i : (zddSingleVertexForbidden edgeOrder v).Node), m - i.1 = r →
      ∀ (A : Finset (Fin m)), (∀ j ∈ A, i.1 ≤ j.1) →
      ((zddSingleVertexForbidden edgeOrder v).AcceptPath (.nonTerm i) A ↔
        ∀ j ∈ A, v ∉ edgeAt edgeOrder j) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i hr A hA
    rw [ZDD.acceptPath_nonTerm_iff]
    let i' : Fin m := (zddSingleVertexForbidden edgeOrder v).label i
    have hi'_eq : i' = (i : Fin m) := rfl
    change (i' ∉ A ∧ (zddSingleVertexForbidden edgeOrder v).AcceptPath
        ((zddSingleVertexForbidden edgeOrder v).lo i) A) ∨
      (i' ∈ A ∧ (zddSingleVertexForbidden edgeOrder v).AcceptPath
        ((zddSingleVertexForbidden edgeOrder v).hi i) (A.erase i')) ↔ _
    by_cases hiA : i' ∈ A
    · simp only [hiA, not_true_eq_false, false_and, true_and, false_or]
      have hhi : (zddSingleVertexForbidden edgeOrder v).hi i =
          if v ∈ edgeAt edgeOrder i' then .bot
          else if h : i'.1 + 1 < m then
            .nonTerm (⟨i'.1 + 1, h⟩ : (zddSingleVertexForbidden edgeOrder v).Node)
          else .top := rfl
      rw [hhi]
      split_ifs with hv hnext
      · rw [ZDD.acceptPath_bot_iff]
        simp only [false_iff, not_forall]
        exact ⟨i', hiA, not_not.mpr hv⟩
      · have hA' : ∀ j ∈ A.erase i', i'.1 + 1 ≤ j.1 := by
          intro j hj
          have hne : j ≠ i' := (Finset.mem_erase.mp hj).1
          have hle := hA j (Finset.mem_of_mem_erase hj)
          have hval : j.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
          have : i'.1 = i.1 := congrArg Fin.val hi'_eq
          omega
        let jnext : (zddSingleVertexForbidden edgeOrder v).Node := ⟨i'.1 + 1, hnext⟩
        rw [ih (m - (i'.1 + 1)) (by have : i'.1 = i.1 := congrArg Fin.val hi'_eq; omega)
          jnext rfl (A.erase i') hA']
        constructor
        · intro h j hj
          by_cases hji : j = i'
          · exact hji ▸ hv
          · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · intro h j hj
          exact h j (Finset.mem_of_mem_erase hj)
      · rw [ZDD.acceptPath_top_iff]
        have hAe : A.erase i' = ∅ := by
          ext j
          simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hne hjA
          have hle := hA j hjA
          have hjlt := j.2
          have hval : j.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
          have : i'.1 = i.1 := congrArg Fin.val hi'_eq
          omega
        simp only [hAe, true_iff]
        intro j hj
        have hle := hA j hj
        have hjlt := j.2
        have : i'.1 = i.1 := congrArg Fin.val hi'_eq
        have hji : j = i' := Fin.ext (by omega)
        exact hji ▸ hv
    · simp only [hiA, not_false_eq_true, true_and, false_and, or_false]
      have hlo : (zddSingleVertexForbidden edgeOrder v).lo i =
          if h : i'.1 + 1 < m then
            .nonTerm (⟨i'.1 + 1, h⟩ : (zddSingleVertexForbidden edgeOrder v).Node)
          else .top := rfl
      rw [hlo]
      split_ifs with hnext
      · have hA' : ∀ j ∈ A, i'.1 + 1 ≤ j.1 := by
          intro j hj
          have hle := hA j hj
          have hne : j ≠ i' := fun h ↦ hiA (h ▸ hj)
          have hval : j.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
          have : i'.1 = i.1 := congrArg Fin.val hi'_eq
          omega
        let jnext : (zddSingleVertexForbidden edgeOrder v).Node := ⟨i'.1 + 1, hnext⟩
        exact ih (m - (i'.1 + 1)) (by have : i'.1 = i.1 := congrArg Fin.val hi'_eq; omega)
          jnext rfl A hA'
      · rw [ZDD.acceptPath_top_iff]
        have hAe : A = ∅ := by
          ext j
          simp only [Finset.notMem_empty, iff_false]
          intro hj
          have hle := hA j hj
          have hjlt := j.2
          have hne : j ≠ i' := fun h ↦ hiA (h ▸ hj)
          have hval : j.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
          have : i'.1 = i.1 := congrArg Fin.val hi'_eq
          omega
        simp [hAe]

/-- Exact family characterization of `zddSingleVertexForbidden` (`Sec. 3.4`, `main.tex:394-395`). -/
theorem zddSingleVertexForbidden_mem_family_iff {G : SimpleGraph V}
    (edgeOrder : Fin m ≃ G.edgeSet) (v : V) (A : Finset (Fin m)) :
    A ∈ (zddSingleVertexForbidden edgeOrder v).family ↔ ∀ i ∈ A, v ∉ edgeAt edgeOrder i := by
  rw [ZDD.mem_family_iff]
  have hroot : (zddSingleVertexForbidden edgeOrder v).root =
      if h : 0 < m then
        .nonTerm (⟨0, h⟩ : (zddSingleVertexForbidden edgeOrder v).Node)
      else .top := rfl
  rw [hroot]
  split_ifs with hm
  · let i0 : (zddSingleVertexForbidden edgeOrder v).Node := ⟨0, hm⟩
    exact zddSingleVertexForbidden_acceptPath_iff edgeOrder v m i0 rfl A
      (fun _ _ ↦ Nat.zero_le _)
  · rw [ZDD.acceptPath_top_iff]
    have hAe : A = ∅ := by
      ext j
      exact absurd j.2 (by omega)
    simp [hAe]

end SingleVertexZDD

/-! ### Concrete Witnesses: Figures 1 and 2 (`Sec. 2.2–2.3`, `main.tex:159-161, 173-175`) -/

section ConcreteDDExamples

/-- The ZDD of Figure 1 (`main.tex:159-161`) representing `{{1, 3}, {2, 3}, {3}}`
(0-indexed as `{{0, 2}, {1, 2}, {2}}`). -/
@[expose] def fig1ZDD : ZDD.{0} 3 where
  Node := Fin 3
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label := id
  lo := fun i ↦ match i with
    | ⟨0, _⟩ => .nonTerm ⟨1, by omega⟩
    | ⟨1, _⟩ => .nonTerm ⟨2, by omega⟩
    | ⟨2, _⟩ => .bot
  hi := fun i ↦ match i with
    | ⟨0, _⟩ => .nonTerm ⟨2, by omega⟩
    | ⟨1, _⟩ => .nonTerm ⟨2, by omega⟩
    | ⟨2, _⟩ => .top
  root := .nonTerm ⟨0, by omega⟩
  lo_lt := fun i ↦ by
    match i with
    | ⟨0, _⟩ => rw [id_eq, fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.zero_lt_one
    | ⟨1, _⟩ => rw [id_eq, fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.lt_succ_self 1
    | ⟨2, _⟩ => simp
  hi_lt := fun i ↦ by
    match i with
    | ⟨0, _⟩ => rw [id_eq, fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.zero_lt_two
    | ⟨1, _⟩ => rw [id_eq, fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.lt_succ_self 1
    | ⟨2, _⟩ => simp

/-- Verification of Figure 1 (`main.tex:159-161`): `fig1ZDD` represents exactly
`{{0, 2}, {1, 2}, {2}}` (1-indexed: `{{1, 3}, {2, 3}, {3}}`). -/
theorem fig1ZDD_mem_family_iff (S : Finset (Fin 3)) :
    S ∈ fig1ZDD.family ↔ S = {0, 2} ∨ S = {1, 2} ∨ S = {2} := by
  let n0 : fig1ZDD.Node := (0 : Fin 3)
  let n1 : fig1ZDD.Node := (1 : Fin 3)
  let n2 : fig1ZDD.Node := (2 : Fin 3)
  have h2 : ∀ T : Finset (Fin 3), fig1ZDD.AcceptPath (.nonTerm n2) T ↔ T = {2} := by
    intro T
    rw [ZDD.acceptPath_nonTerm_iff]
    have hlab : fig1ZDD.label n2 = 2 := rfl
    have hlo : fig1ZDD.lo n2 = .bot := rfl
    have hhi : fig1ZDD.hi n2 = .top := rfl
    rw [hlab, hlo, hhi, ZDD.acceptPath_bot_iff, ZDD.acceptPath_top_iff]
    simp only [and_false, false_or]
    constructor
    · rintro ⟨hmem, herase⟩
      have := Finset.insert_erase hmem
      rw [herase] at this
      exact this.symm
    · rintro rfl
      simp
  have h1 : ∀ T : Finset (Fin 3),
      fig1ZDD.AcceptPath (.nonTerm n1) T ↔ T = {1, 2} ∨ T = {2} := by
    intro T
    rw [ZDD.acceptPath_nonTerm_iff]
    have hlab : fig1ZDD.label n1 = 1 := rfl
    have hlo : fig1ZDD.lo n1 = .nonTerm n2 := rfl
    have hhi : fig1ZDD.hi n1 = .nonTerm n2 := rfl
    rw [hlab, hlo, hhi, h2, h2]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hmem, herase⟩)
      · exact Or.inr rfl
      · left
        have := Finset.insert_erase hmem
        rw [herase] at this
        exact this.symm
    · rintro (rfl | rfl)
      · right; exact ⟨by decide, by decide⟩
      · left; exact ⟨by decide, rfl⟩
  rw [ZDD.mem_family_iff]
  change fig1ZDD.AcceptPath (.nonTerm n0) S ↔ _
  rw [ZDD.acceptPath_nonTerm_iff]
  have hlab : fig1ZDD.label n0 = 0 := rfl
  have hlo : fig1ZDD.lo n0 = .nonTerm n1 := rfl
  have hhi : fig1ZDD.hi n0 = .nonTerm n2 := rfl
  rw [hlab, hlo, hhi, h1, h2]
  constructor
  · rintro (⟨_, rfl | rfl⟩ | ⟨hmem, herase⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · left
      have := Finset.insert_erase hmem
      rw [herase] at this
      exact this.symm
  · rintro (rfl | rfl | rfl)
    · right; exact ⟨by decide, by decide⟩
    · left; exact ⟨by decide, Or.inl rfl⟩
    · left; exact ⟨by decide, Or.inr rfl⟩

/-- The TDD of Figure 2 (`main.tex:173-175`) representing
`{{+1, -2}, {+1, -3}, {-2, +3}}` (0-indexed as `{{+0, -1}, {+0, -2}, {-1, +2}}`). -/
@[expose] def fig2TDD : TDD.{0} 3 where
  Node := Fin 5
  fintypeNode := inferInstance
  decEqNode := inferInstance
  label := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | ⟨4, _⟩ => ⟨2, by omega⟩
  zeroChild := fun i ↦ match i with
    | ⟨0, _⟩ => .nonTerm ⟨2, by omega⟩
    | ⟨1, _⟩ => .nonTerm ⟨3, by omega⟩
    | ⟨2, _⟩ => .bot
    | ⟨3, _⟩ => .bot
    | ⟨4, _⟩ => .bot
  posChild := fun i ↦ match i with
    | ⟨0, _⟩ => .nonTerm ⟨1, by omega⟩
    | ⟨1, _⟩ => .bot
    | ⟨2, _⟩ => .bot
    | ⟨3, _⟩ => .bot
    | ⟨4, _⟩ => .top
  negChild := fun i ↦ match i with
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .top
    | ⟨2, _⟩ => .nonTerm ⟨4, by omega⟩
    | ⟨3, _⟩ => .top
    | ⟨4, _⟩ => .bot
  root := .nonTerm ⟨0, by omega⟩
  zero_lt := fun i ↦ by
    match i with
    | ⟨0, _⟩ => rw [fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.zero_lt_one
    | ⟨1, _⟩ => rw [fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.lt_succ_self 1
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp
  pos_lt := fun i ↦ by
    match i with
    | ⟨0, _⟩ => rw [fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.zero_lt_one
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp
  neg_lt := fun i ↦ by
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => rw [fullLabel_nonTerm, WithTop.coe_lt_coe]; exact Nat.lt_succ_self 1
    | ⟨3, _⟩ => simp
    | ⟨4, _⟩ => simp

/-- Verification of Figure 2 (`main.tex:173-175`): `fig2TDD` represents exactly the three signed
sets `{+0, -1}`, `{+0, -2}`, and `{-1, +2}` (1-indexed: `{+1, -2}`, `{+1, -3}`, `{-2, +3}`). -/
theorem fig2TDD_mem_family_iff (S : SignedSet (Fin 3)) :
    S ∈ fig2TDD.family ↔
      (S.pos = {0} ∧ S.neg = {1}) ∨
      (S.pos = {0} ∧ S.neg = {2}) ∨
      (S.pos = {2} ∧ S.neg = {1}) := by
  let n0 : fig2TDD.Node := (0 : Fin 5)
  let n1 : fig2TDD.Node := (1 : Fin 5)
  let n2 : fig2TDD.Node := (2 : Fin 5)
  let n3 : fig2TDD.Node := (3 : Fin 5)
  let n4 : fig2TDD.Node := (4 : Fin 5)
  have h4 : ∀ T : SignedSet (Fin 3),
      fig2TDD.AcceptPath (.nonTerm n4) T ↔ T.pos = {2} ∧ T.neg = ∅ := by
    intro T
    rw [TDD.acceptPath_nonTerm_iff]
    have hlab : fig2TDD.label n4 = 2 := rfl
    have hz : fig2TDD.zeroChild n4 = .bot := rfl
    have hp : fig2TDD.posChild n4 = .top := rfl
    have hn : fig2TDD.negChild n4 = .bot := rfl
    rw [hlab, hz, hp, hn]
    simp only [TDD.acceptPath_bot_iff, TDD.acceptPath_top_iff, and_false, false_or, or_false]
    constructor
    · rintro ⟨hmem, heq⟩
      have hp0 : T.pos.erase 2 = ∅ := by
        have := congrArg SignedSet.pos heq; rwa [SignedSet.pos_erase, SignedSet.pos_empty] at this
      have hn0 : T.neg.erase 2 = ∅ := by
        have := congrArg SignedSet.neg heq; rwa [SignedSet.neg_erase, SignedSet.neg_empty] at this
      have hnotn : (2 : Fin 3) ∉ T.neg := Finset.disjoint_left.mp T.disjoint_pos_neg hmem
      refine ⟨?_, ?_⟩
      · have := Finset.insert_erase hmem; rw [hp0] at this; exact this.symm
      · rwa [Finset.erase_eq_of_notMem hnotn] at hn0
    · rintro ⟨hpT, hnT⟩
      refine ⟨by rw [hpT]; simp, ?_⟩
      ext j <;> simp [hpT, hnT]
  have h3 : ∀ T : SignedSet (Fin 3),
      fig2TDD.AcceptPath (.nonTerm n3) T ↔ T.pos = ∅ ∧ T.neg = {2} := by
    intro T
    rw [TDD.acceptPath_nonTerm_iff]
    have hlab : fig2TDD.label n3 = 2 := rfl
    have hz : fig2TDD.zeroChild n3 = .bot := rfl
    have hp : fig2TDD.posChild n3 = .bot := rfl
    have hn : fig2TDD.negChild n3 = .top := rfl
    rw [hlab, hz, hp, hn]
    simp only [TDD.acceptPath_bot_iff, TDD.acceptPath_top_iff, and_false, false_or]
    constructor
    · rintro ⟨hmem, heq⟩
      have hp0 : T.pos.erase 2 = ∅ := by
        have := congrArg SignedSet.pos heq; rwa [SignedSet.pos_erase, SignedSet.pos_empty] at this
      have hn0 : T.neg.erase 2 = ∅ := by
        have := congrArg SignedSet.neg heq; rwa [SignedSet.neg_erase, SignedSet.neg_empty] at this
      have hnotp : (2 : Fin 3) ∉ T.pos := Finset.disjoint_right.mp T.disjoint_pos_neg hmem
      refine ⟨?_, ?_⟩
      · rwa [Finset.erase_eq_of_notMem hnotp] at hp0
      · have := Finset.insert_erase hmem; rw [hn0] at this; exact this.symm
    · rintro ⟨hpT, hnT⟩
      refine ⟨by rw [hnT]; simp, ?_⟩
      ext j <;> simp [hpT, hnT]
  have h2 : ∀ T : SignedSet (Fin 3),
      fig2TDD.AcceptPath (.nonTerm n2) T ↔ T.pos = {2} ∧ T.neg = {1} := by
    intro T
    rw [TDD.acceptPath_nonTerm_iff]
    have hlab : fig2TDD.label n2 = 1 := rfl
    have hz : fig2TDD.zeroChild n2 = .bot := rfl
    have hp : fig2TDD.posChild n2 = .bot := rfl
    have hn : fig2TDD.negChild n2 = .nonTerm n4 := rfl
    rw [hlab, hz, hp, hn, h4]
    simp only [TDD.acceptPath_bot_iff, and_false, false_or]
    constructor
    · rintro ⟨hmem, hp0, hn0⟩
      have hnotp : (1 : Fin 3) ∉ T.pos := Finset.disjoint_right.mp T.disjoint_pos_neg hmem
      refine ⟨?_, ?_⟩
      · rwa [SignedSet.pos_erase, Finset.erase_eq_of_notMem hnotp] at hp0
      · have := Finset.insert_erase hmem; rw [SignedSet.neg_erase] at hn0; rw [hn0] at this
        exact this.symm
    · rintro ⟨hpT, hnT⟩
      refine ⟨by rw [hnT]; simp, ?_, ?_⟩
      · rw [SignedSet.pos_erase, hpT]; decide
      · rw [SignedSet.neg_erase, hnT]; decide
  have h1 : ∀ T : SignedSet (Fin 3),
      fig2TDD.AcceptPath (.nonTerm n1) T ↔
        (T.pos = ∅ ∧ T.neg = {2}) ∨ (T.pos = ∅ ∧ T.neg = {1}) := by
    intro T
    rw [TDD.acceptPath_nonTerm_iff]
    have hlab : fig2TDD.label n1 = 1 := rfl
    have hz : fig2TDD.zeroChild n1 = .nonTerm n3 := rfl
    have hp : fig2TDD.posChild n1 = .bot := rfl
    have hn : fig2TDD.negChild n1 = .top := rfl
    rw [hlab, hz, hp, hn, h3]
    simp only [TDD.acceptPath_bot_iff, TDD.acceptPath_top_iff, and_false, false_or]
    constructor
    · rintro (⟨_, hp0, hn0⟩ | ⟨hmem, heq⟩)
      · exact Or.inl ⟨hp0, hn0⟩
      · right
        have hp0 : T.pos.erase 1 = ∅ := by
          have := congrArg SignedSet.pos heq
          rwa [SignedSet.pos_erase, SignedSet.pos_empty] at this
        have hn0 : T.neg.erase 1 = ∅ := by
          have := congrArg SignedSet.neg heq
          rwa [SignedSet.neg_erase, SignedSet.neg_empty] at this
        have hnotp : (1 : Fin 3) ∉ T.pos := Finset.disjoint_right.mp T.disjoint_pos_neg hmem
        refine ⟨?_, ?_⟩
        · rwa [Finset.erase_eq_of_notMem hnotp] at hp0
        · have := Finset.insert_erase hmem; rw [hn0] at this; exact this.symm
    · rintro (⟨hpT, hnT⟩ | ⟨hpT, hnT⟩)
      · left
        refine ⟨?_, hpT, hnT⟩
        rw [SignedSet.mem_abs, hpT, hnT]; decide
      · right
        refine ⟨by rw [hnT]; simp, ?_⟩
        ext j <;> simp [hpT, hnT]
  rw [TDD.mem_family_iff]
  change fig2TDD.AcceptPath (.nonTerm n0) S ↔ _
  rw [TDD.acceptPath_nonTerm_iff]
  have hlab : fig2TDD.label n0 = 0 := rfl
  have hz : fig2TDD.zeroChild n0 = .nonTerm n2 := rfl
  have hp : fig2TDD.posChild n0 = .nonTerm n1 := rfl
  have hn : fig2TDD.negChild n0 = .bot := rfl
  rw [hlab, hz, hp, hn, h2, h1]
  simp only [TDD.acceptPath_bot_iff, and_false, or_false]
  constructor
  · rintro (⟨_, hp0, hn0⟩ | ⟨hmem, ⟨hp0, hn0⟩ | ⟨hp0, hn0⟩⟩)
    · exact Or.inr (Or.inr ⟨hp0, hn0⟩)
    · right; left
      have hnotn : (0 : Fin 3) ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hmem
      refine ⟨?_, ?_⟩
      · have := Finset.insert_erase hmem; rw [SignedSet.pos_erase] at hp0; rw [hp0] at this
        exact this.symm
      · rwa [SignedSet.neg_erase, Finset.erase_eq_of_notMem hnotn] at hn0
    · left
      have hnotn : (0 : Fin 3) ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hmem
      refine ⟨?_, ?_⟩
      · have := Finset.insert_erase hmem; rw [SignedSet.pos_erase] at hp0; rw [hp0] at this
        exact this.symm
      · rwa [SignedSet.neg_erase, Finset.erase_eq_of_notMem hnotn] at hn0
  · rintro (⟨hpS, hnS⟩ | ⟨hpS, hnS⟩ | ⟨hpS, hnS⟩)
    · right
      refine ⟨by rw [hpS]; simp, Or.inr ⟨?_, ?_⟩⟩
      · rw [SignedSet.pos_erase, hpS]; decide
      · rw [SignedSet.neg_erase, hnS]; decide
    · right
      refine ⟨by rw [hpS]; simp, Or.inl ⟨?_, ?_⟩⟩
      · rw [SignedSet.pos_erase, hpS]; decide
      · rw [SignedSet.neg_erase, hnS]; decide
    · left
      refine ⟨?_, hpS, hnS⟩
      rw [SignedSet.mem_abs, hpS, hnS]; decide

end ConcreteDDExamples

end Papers.arxiv_1804_02160
