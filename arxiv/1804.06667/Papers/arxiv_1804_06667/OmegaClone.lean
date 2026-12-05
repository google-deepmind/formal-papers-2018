module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06667.Flattening
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# $\omega$-Clones, Homomorphisms, Recognition, and Quotient Algebras

Formalizes $\omega$-clones (Eilenberg–Moore algebras for the monad $\mathsf{C}$), $\omega$-clone
homomorphisms, the free $\omega$-clone $\mathsf{C}\Sigma$, recognition of tree languages,
rank-wise finiteness, finite generation, the non-existence of finite $\omega$-clones with an
element of rank $> 1$, and the surjective quotient lemma for $\omega$-clones (Bojańczyk and Klin,
`arXiv:1804.06667`, Section 3 and Section 4).

## Main definitions

* `OmegaClone` : an $\omega$-clone `(A, pr^A)` satisfying the unit and associativity axioms.
* `OmegaCloneHom` : an $\omega$-clone homomorphism commuting with products.
* `freeOmegaClone` : the free $\omega$-clone `Clone S` over a ranked set `S`.
* `OmegaClone.Recognizes` : recognition of a tree language `L : Set (RankedTree S)`.
* `OmegaClone.IsGeneratedBy`, `OmegaClone.IsFinitelyGenerated` : generation by a subset `G ⊆ A`.
* `omegaCloneOfSurj` : induced $\omega$-clone structure along a surjective commuting square.

## Main results

* `freeOmegaClone_lift_unique` : universal property of the free $\omega$-clone.
* `OmegaClone.recognizes_iff_total` : equivalence between rank-0 and total-subset recognition.
* `OmegaClone.isFinitelyGenerated_of_surj_free` : surjective homomorphic images of free
  $\omega$-clones over finite alphabets are finitely generated.
* `OmegaClone.not_isFiniteRanked_of_exists_rank_gt_one` : any $\omega$-clone with an element of
  rank $\ge 2$ is non-empty on every rank and hence not globally finite.
-/

public section

namespace Papers.arxiv_1804_06667

universe u v w

/-- An $\omega$-clone consists of a ranked set `carrier` equipped with a rank-preserving product
operation `pr : C carrier → carrier` satisfying the unit and associativity laws of an
Eilenberg–Moore algebra for `Clone`. -/
structure OmegaClone : Type (u + 1) where
  /-- The underlying ranked set of elements sorted by rank `n : ℕ`. -/
  carrier : ℕ → Type u
  /-- The product operation $\mathsf{pr}^A : \mathsf{C} A \to A$. -/
  pr : RankedFun (Clone carrier) carrier
  /-- Unit law: `pr (η a) = a`. -/
  pr_eta : ∀ (n : ℕ) (a : carrier n), pr n (Clone.eta n a) = a
  /-- Associativity law: `pr (μ t) = pr (C pr t)`. -/
  pr_mu : ∀ (n : ℕ) (t : Clone (Clone carrier) n),
    pr n (Clone.mu n t) = pr n (Clone.map pr n t)

/-- An $\omega$-clone homomorphism from `A` to `B` is a rank-preserving function commuting with
the product operations. -/
@[ext]
structure OmegaCloneHom (A : OmegaClone.{u}) (B : OmegaClone.{v}) : Type (max u v) where
  /-- The underlying rank-preserving function `A → B`. -/
  toFun : RankedFun A.carrier B.carrier
  /-- Compatibility with the product operations: `h (pr^A t) = pr^B (C h t)`. -/
  map_pr : ∀ (n : ℕ) (t : Clone A.carrier n),
    toFun n (A.pr n t) = B.pr n (Clone.map toFun n t)

namespace OmegaCloneHom

/-- Identity homomorphism on an $\omega$-clone. -/
def id (A : OmegaClone.{u}) : OmegaCloneHom A A where
  toFun _ a := a
  map_pr n t := by simp

/-- Composition of $\omega$-clone homomorphisms. -/
def comp {A : OmegaClone.{u}} {B : OmegaClone.{v}} {C : OmegaClone.{w}}
    (g : OmegaCloneHom B C) (f : OmegaCloneHom A B) : OmegaCloneHom A C where
  toFun n a := g.toFun n (f.toFun n a)
  map_pr n t := by
    rw [f.map_pr, g.map_pr, Clone.map_comp]

end OmegaCloneHom

/-- The free $\omega$-clone over a ranked set `S`, with carrier `Clone S` and flattening `Clone.mu`
as product operation. -/
abbrev freeOmegaClone (S : ℕ → Type u) : OmegaClone.{u} where
  carrier := Clone S
  pr := Clone.mu
  pr_eta := Clone.mu_eta
  pr_mu := Clone.mu_mu

/-- Unique extension of a rank-preserving map `f : S → A` to an $\omega$-clone homomorphism
`freeOmegaClone S → A`. -/
def freeOmegaCloneLift {S : ℕ → Type u} {A : OmegaClone.{v}}
    (f : RankedFun S A.carrier) : OmegaCloneHom (freeOmegaClone S) A where
  toFun n t := A.pr n (Clone.map f n t)
  map_pr n t := by
    change A.pr n (Clone.map f n (Clone.mu n t)) =
      A.pr n (Clone.map (fun k s ↦ A.pr k (Clone.map f k s)) n t)
    rw [Clone.map_mu, A.pr_mu, Clone.map_comp]

/-- `freeOmegaCloneLift f` extends `f` along `Clone.eta`. -/
theorem freeOmegaCloneLift_eta {S : ℕ → Type u} {A : OmegaClone.{v}}
    (f : RankedFun S A.carrier) (n : ℕ) (σ : S n) :
    (freeOmegaCloneLift f).toFun n (Clone.eta n σ) = f n σ := by
  unfold freeOmegaCloneLift
  dsimp only
  rw [Clone.map_eta, A.pr_eta]

/-- Universal property of `freeOmegaClone S`: any homomorphism agreeing with `f` on `Clone.eta`
equals `freeOmegaCloneLift f`. -/
theorem freeOmegaClone_lift_unique {S : ℕ → Type u} {A : OmegaClone.{v}}
    (f : RankedFun S A.carrier) (h : OmegaCloneHom (freeOmegaClone S) A)
    (hη : ∀ (n : ℕ) (σ : S n), h.toFun n (Clone.eta n σ) = f n σ) :
    h = freeOmegaCloneLift f := by
  apply OmegaCloneHom.ext
  funext n t
  unfold freeOmegaCloneLift
  dsimp only
  calc
    h.toFun n t = h.toFun n (Clone.mu n (Clone.map Clone.eta n t)) := by rw [Clone.mu_map_eta]
    _ = A.pr n (Clone.map h.toFun n (Clone.map Clone.eta n t)) := h.map_pr n _
    _ = A.pr n (Clone.map (fun k σ ↦ h.toFun k (Clone.eta k σ)) n t) := by rw [Clone.map_comp]
    _ = A.pr n (Clone.map f n t) := by
      have hfun : (fun k σ ↦ h.toFun k (Clone.eta k σ)) = f := by
        funext k σ
        exact hη k σ
      rw [hfun]

namespace OmegaClone

/-- An $\omega$-clone `A` recognizes a tree language `L : Set (RankedTree S)` if there exist a
homomorphism `h : freeOmegaClone S → A` and a subset `B ⊆ A_0` whose preimage along `h` on rank-0
trees is `L`. -/
def Recognizes (A : OmegaClone.{u}) {S : ℕ → Type v} (L : Set (RankedTree S)) : Prop :=
  ∃ (h : OmegaCloneHom (freeOmegaClone S) A) (B : Set (A.carrier 0)),
    ∀ t : RankedTree S, t ∈ L ↔ h.toFun 0 (rankedTreeEquivCloneZero S t) ∈ B

/-- Characterization of `OmegaClone.Recognizes`. -/
theorem recognizes_iff (A : OmegaClone.{u}) {S : ℕ → Type v} (L : Set (RankedTree S)) :
    A.Recognizes L ↔
      ∃ (h : OmegaCloneHom (freeOmegaClone S) A) (B : Set (A.carrier 0)),
        ∀ t : RankedTree S, t ∈ L ↔ h.toFun 0 (rankedTreeEquivCloneZero S t) ∈ B :=
  Iff.rfl

/-- Equivalence between rank-0 recognition and total-subset inverse-image recognition
(`h⁻¹(B) = L` viewed inside the total ranked sets `Σ n, Clone S n` and `Σ n, A.carrier n`). -/
theorem recognizes_iff_total (A : OmegaClone.{u}) {S : ℕ → Type v} (L : Set (RankedTree S)) :
    A.Recognizes L ↔
      ∃ (h : OmegaCloneHom (freeOmegaClone S) A) (B : Set (Σ n : ℕ, A.carrier n)),
        (fun x : Σ n : ℕ, Clone S n ↦ (⟨x.1, h.toFun x.1 x.2⟩ : Σ n : ℕ, A.carrier n)) ⁻¹' B =
          (fun t : RankedTree S ↦
            (⟨0, rankedTreeEquivCloneZero S t⟩ : Σ n : ℕ, Clone S n)) '' L := by
  constructor
  · rintro ⟨h, B₀, hB⟩
    refine ⟨h, { y | ∃ hy : y.1 = 0, (hy ▸ y.2 : A.carrier 0) ∈ B₀ }, ?_⟩
    ext ⟨n, t⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨rfl, ht⟩
      refine ⟨(rankedTreeEquivCloneZero S).symm t, ?_, ?_⟩
      · rw [hB, Equiv.apply_symm_apply]
        exact ht
      · simp
    · rintro ⟨t₀, ht₀, heq⟩
      injection heq with hn htree
      subst hn
      cases htree
      exact ⟨rfl, (hB t₀).mp ht₀⟩
  · rintro ⟨h, B, hB⟩
    refine ⟨h, { a : A.carrier 0 | (⟨0, a⟩ : Σ n : ℕ, A.carrier n) ∈ B }, ?_⟩
    intro t
    have hmem :
        (⟨0, rankedTreeEquivCloneZero S t⟩ : Σ n : ℕ, Clone S n) ∈
          (fun x : Σ n : ℕ, Clone S n ↦ (⟨x.1, h.toFun x.1 x.2⟩ : Σ n : ℕ, A.carrier n)) ⁻¹' B ↔
        (⟨0, rankedTreeEquivCloneZero S t⟩ : Σ n : ℕ, Clone S n) ∈
          (fun t' : RankedTree S ↦
            (⟨0, rankedTreeEquivCloneZero S t'⟩ : Σ n : ℕ, Clone S n)) '' L := by
      rw [hB]
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq] at hmem ⊢
    constructor
    · intro ht
      exact hmem.mpr ⟨t, ht, rfl⟩
    · intro ha
      rcases hmem.mp ha with ⟨t', ht', heq⟩
      injection heq with _ htree
      have := (rankedTreeEquivCloneZero S).injective htree
      subst this
      exact ht'

/-- An $\omega$-clone `A` is generated by a ranked subset `G ⊆ A` if every element of `A` is the
product of some term in `Clone G`. -/
def IsGeneratedBy (A : OmegaClone.{u}) (G : ∀ n : ℕ, Set (A.carrier n)) : Prop :=
  ∀ (n : ℕ) (a : A.carrier n),
    ∃ t : Clone (fun k ↦ { x : A.carrier k // x ∈ G k }) n,
      A.pr n (Clone.map (fun _ x ↦ x.1) n t) = a

/-- Characterization of `IsGeneratedBy`. -/
theorem isGeneratedBy_iff (A : OmegaClone.{u}) (G : ∀ n : ℕ, Set (A.carrier n)) :
    A.IsGeneratedBy G ↔
      ∀ (n : ℕ) (a : A.carrier n),
        ∃ t : Clone (fun k ↦ { x : A.carrier k // x ∈ G k }) n,
          A.pr n (Clone.map (fun _ x ↦ x.1) n t) = a :=
  Iff.rfl

/-- Generating sets are upward-closed under inclusion. -/
theorem isGeneratedBy_mono {A : OmegaClone.{u}} {G G' : ∀ n : ℕ, Set (A.carrier n)}
    (hsub : ∀ n, G n ⊆ G' n) (hG : A.IsGeneratedBy G) : A.IsGeneratedBy G' := by
  intro n a
  rcases hG n a with ⟨t, ht⟩
  refine ⟨Clone.map (fun k x ↦ ⟨x.1, hsub k x.2⟩) n t, ?_⟩
  rw [Clone.map_comp]
  exact ht

/-- An $\omega$-clone `A` is finitely generated if it is generated by some finite ranked subset
`G ⊆ A`. -/
def IsFinitelyGenerated (A : OmegaClone.{u}) : Prop :=
  ∃ (G : ∀ n : ℕ, Set (A.carrier n)),
    IsFiniteRanked (fun k ↦ { x : A.carrier k // x ∈ G k }) ∧ A.IsGeneratedBy G

/-- Characterization of `IsFinitelyGenerated`. -/
theorem isFinitelyGenerated_iff (A : OmegaClone.{u}) :
    A.IsFinitelyGenerated ↔
      ∃ (G : ∀ n : ℕ, Set (A.carrier n)),
        IsFiniteRanked (fun k ↦ { x : A.carrier k // x ∈ G k }) ∧ A.IsGeneratedBy G :=
  Iff.rfl

/-- Any rank-wise surjective homomorphic image of `freeOmegaClone S` over a finite ranked alphabet
`S` is finitely generated (by the image of `Clone.eta`). -/
theorem isFinitelyGenerated_of_surj_free {S : ℕ → Type v} {A : OmegaClone.{u}}
    (hfin : IsFiniteRanked S) (h : OmegaCloneHom (freeOmegaClone S) A)
    (hsurj : ∀ n : ℕ, Function.Surjective (h.toFun n)) :
    A.IsFinitelyGenerated := by
  let G : ∀ n : ℕ, Set (A.carrier n) :=
    fun n ↦ Set.range (fun σ : S n ↦ h.toFun n (Clone.eta n σ))
  refine ⟨G, ?_, ?_⟩
  · rw [isFiniteRanked_iff] at hfin ⊢
    let φ : (Σ n : ℕ, S n) → (Σ n : ℕ, { x : A.carrier n // x ∈ G n }) :=
      fun ⟨n, σ⟩ ↦ ⟨n, ⟨h.toFun n (Clone.eta n σ), ⟨σ, rfl⟩⟩⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨n, ⟨a, ⟨σ, rfl⟩⟩⟩
      exact ⟨⟨n, σ⟩, rfl⟩
    exact Finite.of_surjective φ hφ
  · intro n a
    rcases hsurj n a with ⟨t, rfl⟩
    change ∃ t' : Clone (fun k ↦ { x : A.carrier k // x ∈ G k }) n,
      A.pr n (Clone.map (fun _ x ↦ x.1) n t') = h.toFun n t
    let t0 : Clone S n := t
    refine ⟨Clone.map (fun k σ ↦ ⟨h.toFun k (Clone.eta k σ), ⟨σ, rfl⟩⟩) n t0, ?_⟩
    rw [Clone.map_comp]
    calc
      A.pr n (Clone.map (fun k σ ↦ h.toFun k (Clone.eta k σ)) n t0)
          = A.pr n (Clone.map h.toFun n (Clone.map Clone.eta n t0)) := by rw [Clone.map_comp]
      _ = h.toFun n (Clone.mu n (Clone.map Clone.eta n t0)) := (h.map_pr n _).symm
      _ = h.toFun n t0 := by rw [Clone.mu_map_eta]

/-- Construct an $\omega$-clone structure on `A` from an $\omega$-clone `B`, a rank-wise
surjective function `h : B → A`, and a map `g : C A → A` completing the commuting square
`g ∘ C h = h ∘ pr^B` (Section 4, lines 501–506). -/
@[expose]
noncomputable def ofSurj (B : OmegaClone.{u}) (A : ℕ → Type v)
    (h : RankedFun B.carrier A) (hsurj : ∀ n : ℕ, Function.Surjective (h n))
    (g : RankedFun (Clone A) A)
    (hcomm : ∀ (n : ℕ) (t : Clone B.carrier n), g n (Clone.map h n t) = h n (B.pr n t)) :
    OmegaClone.{v} where
  carrier := A
  pr := g
  pr_eta n a := by
    rcases hsurj n a with ⟨b, rfl⟩
    rw [← Clone.map_eta, hcomm, B.pr_eta]
  pr_mu n T := by
    let s : RankedFun A B.carrier := fun k x ↦ Classical.choose (hsurj k x)
    have hs : ∀ (k : ℕ) (x : A k), h k (s k x) = x :=
      fun k x ↦ Classical.choose_spec (hsurj k x)
    let U : Clone (Clone B.carrier) n := Clone.map (Clone.map s) n T
    have hU : Clone.map (Clone.map h) n U = T := by
      dsimp only [U]
      rw [Clone.map_comp]
      have hcomp : (fun k x ↦ Clone.map h k (Clone.map s k x)) = fun _ x ↦ x := by
        funext k x
        rw [Clone.map_comp]
        have hid : (fun m y ↦ h m (s m y)) = fun _ y ↦ y := by
          funext m y
          exact hs m y
        rw [hid, Clone.map_id]
      rw [hcomp, Clone.map_id]
    calc
      g n (Clone.mu n T) = g n (Clone.mu n (Clone.map (Clone.map h) n U)) := by rw [hU]
      _ = g n (Clone.map h n (Clone.mu n U)) := by rw [← Clone.map_mu]
      _ = h n (B.pr n (Clone.mu n U)) := hcomm n _
      _ = h n (B.pr n (Clone.map B.pr n U)) := by rw [B.pr_mu]
      _ = g n (Clone.map h n (Clone.map B.pr n U)) := (hcomm n _).symm
      _ = g n (Clone.map (fun k x ↦ h k (B.pr k x)) n U) := by rw [Clone.map_comp]
      _ = g n (Clone.map (fun k x ↦ g k (Clone.map h k x)) n U) := by
        have hfg : (fun k x ↦ h k (B.pr k x)) = fun k x ↦ g k (Clone.map h k x) := by
          funext k x
          exact (hcomm k x).symm
        rw [hfg]
      _ = g n (Clone.map g n (Clone.map (Clone.map h) n U)) := by rw [← Clone.map_comp]
      _ = g n (Clone.map g n T) := by rw [hU]

/-- The surjective map `h` becomes an $\omega$-clone homomorphism `B → ofSurj B A h ...`. -/
noncomputable def homOfSurj (B : OmegaClone.{u}) (A : ℕ → Type v)
    (h : RankedFun B.carrier A) (hsurj : ∀ n : ℕ, Function.Surjective (h n))
    (g : RankedFun (Clone A) A)
    (hcomm : ∀ (n : ℕ) (t : Clone B.carrier n), g n (Clone.map h n t) = h n (B.pr n t)) :
    OmegaCloneHom B (ofSurj B A h hsurj g hcomm) where
  toFun := h
  map_pr n t := (hcomm n t).symm

/-- Construct an element of `Clone S 0` from a single symbol `σ : S k` of rank `k`
(the infinite full `k`-ary tree labeled everywhere by `σ`). -/
private def constCloneZero {S : ℕ → Type u} {k : ℕ} (σ : S k) : Clone S 0 where
  tree :=
    { label := fun u ↦ if ∀ d ∈ u, d < k then some ⟨k, .sym σ⟩ else none
      root_isSome := by simp
      children_iff := fun u i ↦ by
        constructor
        · intro h
          split_ifs at h with hall
          · have hu : ∀ d ∈ u, d < k := fun d hd ↦ hall d (List.mem_append_left [i] hd)
            have hi : i < k := hall i (List.mem_append_right u (List.mem_singleton_self i))
            exact ⟨k, .sym σ, by split_ifs; rfl, hi⟩
          · simp at h
        · rintro ⟨k', sym, hu, hi⟩
          split_ifs at hu with hall
          injection hu with hp
          cases hp
          have hall' : ∀ d ∈ u ++ [i], d < k := by
            intro d hd
            rw [List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact hall d hd
            · exact hi
          split_ifs
          rfl }
  allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun i ↦ Fin.elim0 i
  root_not_port := (PreTerm.rootNotPort_iff _).mpr fun i ↦ Fin.elim0 i

/-- Node-labeling function for a comb term with `n + 1` ports built from a rank-`k` symbol. -/
private def combLabel {S : ℕ → Type u} {k : ℕ} (σ : S k) (n : ℕ) (u : List ℕ) :
    Option (Σ m : ℕ, PortSym S (n + 1) m) :=
  if u = List.replicate u.length 1 ∧ u.length ≤ n then
    if u.length < n then
      some ⟨k, .sym σ⟩
    else
      some ⟨0, .port ⟨n, Nat.lt_succ_self n⟩⟩
  else
    match u.reverse with
    | d :: rest =>
      if hrest : rest.reverse = List.replicate rest.length 1 ∧ rest.length < n ∧ d < k ∧ d ≠ 1 then
        if d = 0 then
          some ⟨0, .port ⟨rest.length, Nat.lt_trans hrest.2.1 (Nat.lt_succ_self n)⟩⟩
        else
          some ⟨0, .port ⟨0, Nat.zero_lt_succ n⟩⟩
      else
        none
    | [] => none

/-- Construct a comb term in `Clone S (n + 1)` from a single symbol `σ : S k` of rank `k ≥ 2`
for `n > 0`. -/
private def combCloneSucc {S : ℕ → Type u} {k : ℕ} (hk : 2 ≤ k) (σ : S k)
    (n : ℕ) (hn : 0 < n) :
    Clone S (n + 1) where
  tree :=
    { label := combLabel σ n
      root_isSome := by simp [combLabel, hn]
      children_iff := fun u i ↦ by
        have hrev : (u ++ [i]).reverse = i :: u.reverse := by simp
        by_cases hu : u = List.replicate u.length 1 ∧ u.length < n
        · have hlen : u.length ≤ n := Nat.le_of_lt hu.2
          have hulbl : combLabel σ n u = some ⟨k, .sym σ⟩ := by
            unfold combLabel
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hu.1, hlen⟩)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu.2))]
          by_cases hi1 : i = 1
          · subst hi1
            have hrep : u ++ [1] = List.replicate (u ++ [1]).length 1 := by
              conv_lhs => rw [hu.1]
              rw [List.length_append, List.length_singleton, List.replicate_succ']
            have hlen' : (u ++ [1]).length ≤ n := by
              rw [List.length_append, List.length_singleton]
              exact hu.2
            have h1k : 1 < k := lt_of_lt_of_le Nat.one_lt_two hk
            constructor
            · intro _
              exact ⟨k, .sym σ, hulbl, h1k⟩
            · intro _
              unfold combLabel
              rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hrep, hlen'⟩))]
              split_ifs <;> rfl
          · have hnotrep : ¬ (u ++ [i] = List.replicate (u ++ [i]).length 1 ∧
                (u ++ [i]).length ≤ n) := by
              intro h
              have hmem : i ∈ List.replicate (u ++ [i]).length 1 := by
                rw [← h.1]
                exact List.mem_append_right u (List.mem_singleton_self i)
              rw [List.mem_replicate] at hmem
              exact hi1 hmem.2
            have hrr : u.reverse.reverse = List.replicate u.reverse.length 1 := by
              simpa [List.length_reverse] using hu.1
            have hrl : u.reverse.length < n := by
              simpa [List.length_reverse] using hu.2
            constructor
            · intro h
              simp only [combLabel, hnotrep, ↓reduceIte, hrev] at h
              split_ifs at h with hcond _
              · exact ⟨k, .sym σ, hulbl, hcond.2.2.1⟩
              · exact ⟨k, .sym σ, hulbl, hcond.2.2.1⟩
              · simp at h
            · rintro ⟨k', sym', h', hlt⟩
              rw [hulbl] at h'
              injection h' with hp
              cases hp
              have hcond : u.reverse.reverse = List.replicate u.reverse.length 1 ∧
                  u.reverse.length < n ∧ i < k ∧ i ≠ 1 := ⟨hrr, hrl, hlt, hi1⟩
              unfold combLabel
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotrep h)), hrev]
              dsimp only
              split_ifs <;> rfl
        · have hu_not_sym : ∀ (k' : ℕ) (sym' : PortSym S (n + 1) k'),
              combLabel σ n u = some ⟨k', sym'⟩ → ¬ i < k' := by
            intro k' sym' h'
            unfold combLabel at h'
            split_ifs at h' with h0 hlt
            · exact False.elim (hu ⟨h0.1, hlt⟩)
            · injection h' with hp; cases hp; exact Nat.not_lt_zero i
            · cases hru : u.reverse with
              | nil => simp [hru] at h'
              | cons d rest =>
                simp only [hru] at h'
                split_ifs at h' with hcond hd0
                · injection h' with hp; cases hp; exact Nat.not_lt_zero i
                · injection h' with hp; cases hp; exact Nat.not_lt_zero i
          have hnotrep : ¬ (u ++ [i] = List.replicate (u ++ [i]).length 1 ∧
              (u ++ [i]).length ≤ n) := by
            intro h
            have hlen : u.length < n := by
              have hle := h.2
              rw [List.length_append, List.length_singleton] at hle
              exact Nat.lt_of_succ_le hle
            have hrep : u = List.replicate u.length 1 := by
              have h1 := h.1
              rw [List.length_append, List.length_singleton, List.replicate_succ'] at h1
              exact List.append_inj_left' h1 rfl
            exact hu ⟨hrep, hlen⟩
          have hnotcond : ¬ (u.reverse.reverse = List.replicate u.reverse.length 1 ∧
              u.reverse.length < n ∧ i < k ∧ i ≠ 1) := by
            intro h
            have h1 : u = List.replicate u.length 1 := by
              simpa [List.length_reverse] using h.1
            have h2 : u.length < n := by
              simpa [List.length_reverse] using h.2.1
            exact hu ⟨h1, h2⟩
          constructor
          · intro h
            simp only [combLabel, hnotrep, ↓reduceIte, hrev, hnotcond, ↓reduceDIte,
              Option.isSome_none, Bool.false_eq_true] at h
          · rintro ⟨k', sym', h', hlt⟩
            exact False.elim (hu_not_sym k' sym' h' hlt) }
  allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun p ↦ by
    by_cases hp : p.1 < n
    · refine ⟨List.replicate p.1 1 ++ [0], ?_⟩
      have hnotrep : ¬ (List.replicate p.1 1 ++ [0] =
          List.replicate (List.replicate p.1 1 ++ [0]).length 1 ∧
          (List.replicate p.1 1 ++ [0]).length ≤ n) := by
        intro h
        have hmem : (0 : ℕ) ∈ List.replicate (List.replicate p.1 1 ++ [0]).length 1 := by
          rw [← h.1]
          exact List.mem_append_right _ (List.mem_singleton_self 0)
        rw [List.mem_replicate] at hmem
        exact Nat.zero_ne_one hmem.2
      have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_two hk
      simp only [combLabel, hnotrep, ↓reduceIte, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.reverse_replicate,
        List.length_replicate, hp, hk0, ne_eq, zero_ne_one, not_false_eq_true, and_self,
        ↓reduceDIte]
    · have hpn : p.1 = n := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hp) p.2
      refine ⟨List.replicate n 1, ?_⟩
      have hp_eq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hpn
      subst hp_eq
      simp [combLabel]
  root_not_port := (PreTerm.rootNotPort_iff _).mpr fun p h ↦ by
    simp only [combLabel, List.length_nil, List.replicate_zero, Nat.zero_le, and_self, ↓reduceIte,
      hn, Option.some.injEq, Sigma.mk.inj_iff] at h
    rcases h with ⟨hk0, _⟩
    omega

/-- Any $\omega$-clone possessing an element of rank `k ≥ 2` is non-empty on every rank `n`, and
hence its total carrier is not finite (Section 3, line 264). -/
theorem not_isFiniteRanked_of_exists_rank_gt_one (A : OmegaClone.{u})
    {k : ℕ} (hk : 2 ≤ k) (a : A.carrier k) :
    ¬ IsFiniteRanked A.carrier := by
  have hnonempty : ∀ n : ℕ, Nonempty (A.carrier n) := by
    intro n
    cases n with
    | zero => exact ⟨A.pr 0 (constCloneZero a)⟩
    | succ m =>
      cases m with
      | zero =>
        -- Rank 1: root `a` with all `k` children equal to port `0`.
        let t1 : Clone A.carrier 1 :=
          { tree :=
              { label := fun u ↦
                  match u with
                  | [] => some ⟨k, .sym a⟩
                  | [i] => if i < k then some ⟨0, .port ⟨0, Nat.zero_lt_one⟩⟩ else none
                  | _ :: _ :: _ => none
                root_isSome := rfl
                children_iff := fun u i ↦ by
                  cases u with
                  | nil =>
                    simp only [List.nil_append]
                    split_ifs with h
                    · simp only [Option.isSome_some, true_iff]
                      exact ⟨k, .sym a, rfl, h⟩
                    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
                        not_and]
                      intro k' s heq hlt
                      injection heq with hp
                      cases hp
                      exact h hlt
                  | cons d ds =>
                    cases ds with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, Option.isSome_none,
                        Bool.false_eq_true, false_iff, not_exists, not_and]
                      intro k' s heq hlt
                      split_ifs at heq with hd
                      injection heq with hp
                      cases hp
                      exact Nat.not_lt_zero i hlt
                    | cons e es => simp }
            allPortsUsed := (PreTerm.allPortsUsed_iff _).mpr fun p ↦ by
              have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.2)
              subst hp
              exact ⟨[0], by simp [lt_of_lt_of_le Nat.zero_lt_two hk]⟩
            root_not_port := (PreTerm.rootNotPort_iff _).mpr fun p h ↦ by
              simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
              rcases h with ⟨hk0, _⟩
              omega }
        exact ⟨A.pr 1 t1⟩
      | succ m =>
        exact ⟨A.pr (m + 2) (combCloneSucc hk a (m + 1) (Nat.succ_pos m))⟩
  intro hfin
  rw [isFiniteRanked_iff] at hfin
  let f : ℕ → Σ n : ℕ, A.carrier n := fun n ↦ ⟨n, Classical.choice (hnonempty n)⟩
  have hf : Function.Injective f := fun n₁ n₂ h ↦ congrArg Sigma.fst h
  have : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

end OmegaClone

end Papers.arxiv_1804_06667
