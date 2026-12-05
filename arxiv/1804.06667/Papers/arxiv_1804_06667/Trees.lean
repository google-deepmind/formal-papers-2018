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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Option.Basic

/-!
# Infinite Ranked Trees, Ports, and the Ranked Set `Clone`

Formalizes ranked sets, (possibly infinite) ordered ranked trees, infinite branches, regular trees,
terms with ports (`PortSym`, `PreTerm`), and the ranked set `Clone S` ($\mathsf{C}\Sigma$ in
Bojańczyk and Klin, `arXiv:1804.06667`, Section 2 and Section 3), together with its functorial
action `Clone.map` and unit `Clone.eta`.

## Main definitions

* `RankedFun` : rank-preserving functions between ranked sets `ℕ → Type u`.
* `IsFiniteRanked`, `IsRankWiseFinite` : finiteness and rank-wise finiteness of ranked sets.
* `RankedTree` : possibly infinite ordered trees over a ranked set, represented via prefix-closed
  node labelings on `List ℕ`.
* `RankedTree.IsInfBranch`, `RankedTree.IsRegularTree` : infinite branches and regular trees.
* `PortSym`, `PreTerm`, `Clone` : terms over `S` with `n` ports, and $\mathsf{C} S$.
* `Clone.map`, `Clone.eta` : functorial action and unit of $\mathsf{C}$.

## Main results

* `rankedTreeEquivCloneZero` : canonical equivalence `RankedTree S ≃ Clone S 0`.
* `Clone.map_id`, `Clone.map_comp`, `Clone.map_eta` : functor laws and naturality of `η`.
-/

public section

namespace Papers.arxiv_1804_06667

universe u v w

/-- A rank-preserving function between ranked sets (indexed by natural-number ranks). -/
abbrev RankedFun (S : ℕ → Type u) (T : ℕ → Type v) : Type (max u v) :=
  ∀ n : ℕ, S n → T n

/-- A ranked set is finite if its total disjoint union across all ranks is finite. -/
def IsFiniteRanked (S : ℕ → Type u) : Prop :=
  Finite (Σ n : ℕ, S n)

/-- Characterization of `IsFiniteRanked`. -/
theorem isFiniteRanked_iff (S : ℕ → Type u) :
    IsFiniteRanked S ↔ Finite (Σ n : ℕ, S n) :=
  Iff.rfl

/-- A ranked set is rank-wise finite if it is finite on every rank `n`. -/
def IsRankWiseFinite (A : ℕ → Type u) : Prop :=
  ∀ n : ℕ, Finite (A n)

/-- Characterization of `IsRankWiseFinite`. -/
theorem isRankWiseFinite_iff (A : ℕ → Type u) :
    IsRankWiseFinite A ↔ ∀ n : ℕ, Finite (A n) :=
  Iff.rfl

/-- A possibly infinite ordered tree over a ranked set `S`, represented by assigning an optional
ranked label to each finite path `List ℕ` from the root. -/
@[ext]
structure RankedTree (S : ℕ → Type u) : Type u where
  /-- Node labeling: `some ⟨k, σ⟩` if the path is a node with rank-`k` label `σ`, else `none`. -/
  label : List ℕ → Option (Σ k : ℕ, S k)
  /-- The root `[]` is always a node of the tree. -/
  root_isSome : (label []).isSome = true
  /-- A path `u ++ [i]` is a node iff `u` is labeled by a symbol of rank `k > i`. -/
  children_iff : ∀ (u : List ℕ) (i : ℕ),
    (label (u ++ [i])).isSome = true ↔ ∃ (k : ℕ) (σ : S k), label u = some ⟨k, σ⟩ ∧ i < k

namespace RankedTree

variable {S : ℕ → Type u} {T : ℕ → Type v} {U : ℕ → Type w}

/-- Predicate asserting that a path `u : List ℕ` is a valid node of `t`. -/
def IsNode (t : RankedTree S) (u : List ℕ) : Prop :=
  (t.label u).isSome = true

/-- Characterization of `IsNode` via `Option.isSome`. -/
theorem isNode_iff_isSome (t : RankedTree S) (u : List ℕ) :
    t.IsNode u ↔ (t.label u).isSome = true :=
  Iff.rfl

/-- A node with a `some` label satisfies `IsNode`. -/
theorem isNode_of_label_eq_some {t : RankedTree S} {u : List ℕ} {x : Σ k : ℕ, S k}
    (h : t.label u = some x) : t.IsNode u := by
  rw [isNode_iff_isSome, h]
  rfl

/-- A path with label `none` is not a node. -/
theorem not_isNode_of_label_eq_none {t : RankedTree S} {u : List ℕ} (h : t.label u = none) :
    ¬ t.IsNode u := by
  rw [isNode_iff_isSome, h]
  simp

/-- The root `[]` is always a node. -/
@[simp]
theorem isNode_nil (t : RankedTree S) : t.IsNode [] :=
  t.root_isSome

/-- Characterization of `IsNode` via existence of a ranked label. -/
theorem isNode_iff_exists (t : RankedTree S) (u : List ℕ) :
    t.IsNode u ↔ ∃ (k : ℕ) (σ : S k), t.label u = some ⟨k, σ⟩ := by
  unfold IsNode
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨k, σ⟩, h⟩
    exact ⟨k, σ, h⟩
  · rintro ⟨k, σ, h⟩
    exact ⟨⟨k, σ⟩, h⟩

/-- Characterization of child nodes of `u`. -/
theorem isNode_append_singleton_iff (t : RankedTree S) (u : List ℕ) (i : ℕ) :
    t.IsNode (u ++ [i]) ↔ ∃ (k : ℕ) (σ : S k), t.label u = some ⟨k, σ⟩ ∧ i < k :=
  t.children_iff u i

/-- If `u ++ [i]` is a node of `t`, then `u` is a node of `t`. -/
theorem isNode_of_append_singleton {t : RankedTree S} {u : List ℕ} {i : ℕ}
    (h : t.IsNode (u ++ [i])) : t.IsNode u := by
  rw [isNode_append_singleton_iff] at h
  rcases h with ⟨k, σ, hu, _⟩
  rw [isNode_iff_exists]
  exact ⟨k, σ, hu⟩

/-- Node membership is closed under taking prefixes via concatenation. -/
theorem isNode_of_append {t : RankedTree S} {u v : List ℕ} (h : t.IsNode (u ++ v)) :
    t.IsNode u := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton xs x ih =>
    rw [← List.append_assoc] at h
    exact ih (isNode_of_append_singleton h)

/-- Node membership is closed under prefixes (`List.IsPrefix`). -/
theorem isNode_of_prefix {t : RankedTree S} {u v : List ℕ} (huv : u <+: v) (hv : t.IsNode v) :
    t.IsNode u := by
  rcases huv with ⟨w, rfl⟩
  exact isNode_of_append hv

/-- A node with a label of rank `0` has no children. -/
theorem label_append_cons_of_rank_zero {t : RankedTree S} {u : List ℕ} {σ : S 0}
    (hu : t.label u = some ⟨0, σ⟩) (d : ℕ) (ds : List ℕ) :
    t.label (u ++ d :: ds) = none := by
  by_contra hne
  have hnode : t.IsNode (u ++ d :: ds) := by
    unfold IsNode
    cases h : t.label (u ++ d :: ds) with
    | none => exact absurd h hne
    | some _ => rfl
  have hchild : t.IsNode (u ++ [d]) := by
    apply isNode_of_append (v := ds)
    simpa [List.append_assoc] using hnode
  rw [isNode_append_singleton_iff] at hchild
  rcases hchild with ⟨k, σ', h', hlt⟩
  rw [hu] at h'
  injection h' with hpair
  cases hpair
  exact Nat.not_lt_zero d hlt

/-- The subtree of `t` rooted at a node `u`. -/
def subtree (t : RankedTree S) (u : List ℕ) (hu : t.IsNode u) : RankedTree S where
  label w := t.label (u ++ w)
  root_isSome := by simpa [IsNode] using hu
  children_iff w i := by
    rw [← List.append_assoc]
    exact t.children_iff (u ++ w) i

/-- Label lookup in a subtree. -/
@[simp]
theorem subtree_label (t : RankedTree S) (u : List ℕ) (hu : t.IsNode u) (w : List ℕ) :
    (t.subtree u hu).label w = t.label (u ++ w) := by
  unfold subtree
  rfl

/-- Node membership in a subtree. -/
theorem subtree_isNode_iff (t : RankedTree S) (u : List ℕ) (hu : t.IsNode u) (w : List ℕ) :
    (t.subtree u hu).IsNode w ↔ t.IsNode (u ++ w) := by
  unfold IsNode
  rw [subtree_label]

/-- The subtree at the root is the tree itself. -/
@[simp]
theorem subtree_nil (t : RankedTree S) : t.subtree [] t.isNode_nil = t := by
  ext w
  simp

/-- Taking a subtree of a subtree composes paths by concatenation. -/
theorem subtree_subtree (t : RankedTree S) (u : List ℕ) (hu : t.IsNode u)
    (w : List ℕ) (hw : (t.subtree u hu).IsNode w) :
    (t.subtree u hu).subtree w hw =
      t.subtree (u ++ w) ((t.subtree_isNode_iff u hu w).mp hw) := by
  ext z
  simp [List.append_assoc]

/-- Node-wise relabeling of a ranked tree by a rank-preserving function `f`. -/
def map (f : RankedFun S T) (t : RankedTree S) : RankedTree T where
  label u := (t.label u).map (fun x ↦ ⟨x.1, f x.1 x.2⟩)
  root_isSome := by simp [t.root_isSome]
  children_iff u i := by
    simp only [Option.isSome_map]
    rw [t.children_iff u i]
    constructor
    · rintro ⟨k, σ, hu, hlt⟩
      exact ⟨k, f k σ, by simp [hu], hlt⟩
    · rintro ⟨k, γ, hu, hlt⟩
      cases htu : t.label u with
      | none => simp [htu] at hu
      | some x =>
        rcases x with ⟨k', σ⟩
        simp only [htu, Option.map_some, Option.some.injEq] at hu
        injection hu with hk hσ
        subst hk
        exact ⟨k', σ, rfl, hlt⟩

/-- Label lookup in `t.map f`. -/
@[simp]
theorem map_label (f : RankedFun S T) (t : RankedTree S) (u : List ℕ) :
    (t.map f).label u = (t.label u).map (fun x ↦ ⟨x.1, f x.1 x.2⟩) := by
  unfold map
  rfl

/-- Mapping preserves node membership. -/
@[simp]
theorem map_isNode_iff (f : RankedFun S T) (t : RankedTree S) (u : List ℕ) :
    (t.map f).IsNode u ↔ t.IsNode u := by
  unfold IsNode
  simp

/-- Mapping by the identity is the identity. -/
@[simp]
theorem map_id (t : RankedTree S) : t.map (fun _ x ↦ x) = t := by
  ext u
  cases h : t.label u <;> simp [h]

/-- Mapping respects composition of rank-preserving functions. -/
theorem map_comp (f : RankedFun S T) (g : RankedFun T U) (t : RankedTree S) :
    (t.map f).map g = t.map (fun n x ↦ g n (f n x)) := by
  ext u
  cases h : t.label u <;> simp [h]

/-- Mapping commutes with taking subtrees. -/
theorem map_subtree (f : RankedFun S T) (t : RankedTree S) (u : List ℕ) (hu : t.IsNode u) :
    (t.map f).subtree u ((map_isNode_iff f t u).mpr hu) = (t.subtree u hu).map f := by
  ext w
  simp

/-- The finite path of length `n` along an infinite direction sequence `b : ℕ → ℕ`. -/
def branchPrefix (b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => branchPrefix b n ++ [b n]

/-- The `0`-th prefix of any branch is the root `[]`. -/
@[simp]
theorem branchPrefix_zero (b : ℕ → ℕ) : branchPrefix b 0 = [] := by
  unfold branchPrefix
  rfl

/-- The `(n + 1)`-th prefix appends `b n`. -/
@[simp]
theorem branchPrefix_succ (b : ℕ → ℕ) (n : ℕ) :
    branchPrefix b (n + 1) = branchPrefix b n ++ [b n] := by
  rw [branchPrefix]

/-- The length of `branchPrefix b n` is `n`. -/
@[simp]
theorem branchPrefix_length (b : ℕ → ℕ) (n : ℕ) : (branchPrefix b n).length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Indexing into `branchPrefix b n` returns `b i`. -/
@[simp]
theorem branchPrefix_getElem (b : ℕ → ℕ) (n i : ℕ) (hi : i < (branchPrefix b n).length) :
    (branchPrefix b n)[i]'hi = b i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    have hlt : i < n + 1 := by simpa [branchPrefix_length] using hi
    simp only [branchPrefix_succ]
    by_cases h : i < n
    · have h' : i < (branchPrefix b n).length := by rwa [branchPrefix_length]
      rw [List.getElem_append_left h']
      exact ih h'
    · have hi_eq : i = n := by omega
      subst i
      rw [List.getElem_append_right (by rw [branchPrefix_length])]
      simp [branchPrefix_length]

/-- Monotonicity of `branchPrefix` with respect to `List.IsPrefix`. -/
theorem branchPrefix_prefix_of_le (b : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    branchPrefix b m <+: branchPrefix b n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- Predicate asserting that `b : ℕ → ℕ` traces an infinite branch of `t`. -/
def IsInfBranch (t : RankedTree S) (b : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, t.IsNode (branchPrefix b n)

/-- Characterization of `IsInfBranch`. -/
theorem isInfBranch_iff (t : RankedTree S) (b : ℕ → ℕ) :
    t.IsInfBranch b ↔ ∀ n : ℕ, t.IsNode (branchPrefix b n) :=
  Iff.rfl

/-- A single tree is regular if it contains only finitely many distinct subtrees. -/
def IsRegularTree (t : RankedTree S) : Prop :=
  (Set.range (fun u : { u : List ℕ // t.IsNode u } ↦ t.subtree u.1 u.2)).Finite

/-- Characterization of `IsRegularTree`. -/
theorem isRegularTree_iff (t : RankedTree S) :
    t.IsRegularTree ↔
      (Set.range (fun u : { u : List ℕ // t.IsNode u } ↦ t.subtree u.1 u.2)).Finite :=
  Iff.rfl

end RankedTree

/-- Disjoint union of a ranked set `S` with `n` rank-0 port symbols indexed by `Fin n`. -/
inductive PortSym (S : ℕ → Type u) (n : ℕ) : ℕ → Type u
  /-- An alphabet symbol from `S` of rank `k`. -/
  | sym {k : ℕ} (σ : S k) : PortSym S n k
  /-- A port leaf `i ∈ Fin n` of rank `0`. -/
  | port (i : Fin n) : PortSym S n 0

namespace PortSym

/-- Lift a rank-preserving function `f : RankedFun S T` to `PortSym` preserving ports. -/
def map {S : ℕ → Type u} {T : ℕ → Type v} (f : RankedFun S T) (n : ℕ) :
    RankedFun (PortSym S n) (PortSym T n)
  | _, .sym σ => .sym (f _ σ)
  | 0, .port i => .port i

/-- Action of `PortSym.map` on `.sym`. -/
@[simp]
theorem map_sym {S : ℕ → Type u} {T : ℕ → Type v} (f : RankedFun S T) (n k : ℕ) (σ : S k) :
    PortSym.map f n k (.sym σ) = .sym (f k σ) := by
  unfold PortSym.map
  rfl

/-- Action of `PortSym.map` on `.port`. -/
@[simp]
theorem map_port {S : ℕ → Type u} {T : ℕ → Type v} (f : RankedFun S T) (n : ℕ) (i : Fin n) :
    PortSym.map f n 0 (.port i) = .port i := by
  unfold PortSym.map
  rfl

/-- Mapping by identity on `PortSym` is the identity. -/
@[simp]
theorem map_id {S : ℕ → Type u} (n k : ℕ) (x : PortSym S n k) :
    PortSym.map (fun _ y ↦ y) n k x = x := by
  cases x <;> simp

/-- Mapping on `PortSym` respects composition. -/
theorem map_comp {S : ℕ → Type u} {T : ℕ → Type v} {U : ℕ → Type w}
    (f : RankedFun S T) (g : RankedFun T U) (n k : ℕ) (x : PortSym S n k) :
    PortSym.map g n k (PortSym.map f n k x) = PortSym.map (fun m y ↦ g m (f m y)) n k x := by
  cases x <;> simp

end PortSym

/-- A pre-term over `S` with `n` ports (some ports in `Fin n` may not appear, and the root may be
a port). -/
abbrev PreTerm (S : ℕ → Type u) (n : ℕ) : Type u :=
  RankedTree (PortSym S n)

namespace PreTerm

variable {S : ℕ → Type u} {T : ℕ → Type v} {U : ℕ → Type w} {n : ℕ}

/-- Node-wise relabeling of a pre-term preserving ports. -/
def map (f : RankedFun S T) (n : ℕ) (t : PreTerm S n) : PreTerm T n :=
  RankedTree.map (PortSym.map f n) t

/-- Label lookup in `PreTerm.map f n t`. -/
@[simp]
theorem map_label (f : RankedFun S T) (t : PreTerm S n) (u : List ℕ) :
    (PreTerm.map f n t).label u =
      (t.label u).map (fun x ↦ ⟨x.1, PortSym.map f n x.1 x.2⟩) := by
  unfold map
  exact RankedTree.map_label (PortSym.map f n) t u

/-- Mapping preserves node membership. -/
@[simp]
theorem map_isNode_iff (f : RankedFun S T) (t : PreTerm S n) (u : List ℕ) :
    (PreTerm.map f n t).IsNode u ↔ t.IsNode u :=
  RankedTree.map_isNode_iff (PortSym.map f n) t u

/-- Mapping by identity is the identity. -/
@[simp]
theorem map_id (t : PreTerm S n) : PreTerm.map (fun _ x ↦ x) n t = t := by
  ext u
  rw [map_label]
  cases h : t.label u with
  | none => rfl
  | some x =>
    rcases x with ⟨k, s⟩
    simp [PortSym.map_id]

/-- Mapping respects composition. -/
theorem map_comp (f : RankedFun S T) (g : RankedFun T U) (t : PreTerm S n) :
    PreTerm.map g n (PreTerm.map f n t) = PreTerm.map (fun m x ↦ g m (f m x)) n t := by
  ext u
  simp only [map_label, Option.map_map]
  cases h : t.label u with
  | none => rfl
  | some x =>
    rcases x with ⟨k, s⟩
    simp [PortSym.map_comp]

/-- Mapping commutes with taking subtrees. -/
theorem map_subtree (f : RankedFun S T) (t : PreTerm S n) (u : List ℕ) (hu : t.IsNode u) :
    (PreTerm.map f n t).subtree u ((PreTerm.map_isNode_iff f t u).mpr hu) =
      PreTerm.map f n (t.subtree u hu) :=
  RankedTree.map_subtree (PortSym.map f n) t u hu

/-- `PreTerm.HasPort t` holds if some node of `t` is labeled with a port. -/
def HasPort (t : PreTerm S n) : Prop :=
  ∃ (u : List ℕ) (i : Fin n), t.label u = some ⟨0, .port i⟩

/-- Characterization of `PreTerm.HasPort`. -/
theorem hasPort_iff (t : PreTerm S n) :
    HasPort t ↔ ∃ (u : List ℕ) (i : Fin n), t.label u = some ⟨0, .port i⟩ :=
  Iff.rfl

/-- `PreTerm.PortOccursTwice t` holds if some port name occurs at two distinct nodes of `t`. -/
def PortOccursTwice (t : PreTerm S n) : Prop :=
  ∃ (i : Fin n) (u v : List ℕ),
    u ≠ v ∧ t.label u = some ⟨0, .port i⟩ ∧ t.label v = some ⟨0, .port i⟩

/-- Characterization of `PreTerm.PortOccursTwice`. -/
theorem portOccursTwice_iff (t : PreTerm S n) :
    PortOccursTwice t ↔
      ∃ (i : Fin n) (u v : List ℕ),
        u ≠ v ∧ t.label u = some ⟨0, .port i⟩ ∧ t.label v = some ⟨0, .port i⟩ :=
  Iff.rfl

/-- Every port `i : Fin n` occurs at least once in `t`. -/
def AllPortsUsed (t : PreTerm S n) : Prop :=
  ∀ i : Fin n, ∃ u : List ℕ, t.label u = some ⟨0, .port i⟩

/-- Characterization of `PreTerm.AllPortsUsed`. -/
theorem allPortsUsed_iff (t : PreTerm S n) :
    AllPortsUsed t ↔ ∀ i : Fin n, ∃ u : List ℕ, t.label u = some ⟨0, .port i⟩ :=
  Iff.rfl

/-- The root of `t` is not labeled by a port. -/
def RootNotPort (t : PreTerm S n) : Prop :=
  ∀ i : Fin n, t.label [] ≠ some ⟨0, .port i⟩

/-- Characterization of `PreTerm.RootNotPort`. -/
theorem rootNotPort_iff (t : PreTerm S n) :
    RootNotPort t ↔ ∀ i : Fin n, t.label [] ≠ some ⟨0, .port i⟩ :=
  Iff.rfl

/-- Strip port constructors from an optional `PortSym` label. -/
private def stripPortSym : Option (Σ k : ℕ, PortSym S n k) → Option (Σ k : ℕ, S k)
  | some ⟨k, .sym σ⟩ => some ⟨k, σ⟩
  | _ => none

private theorem stripPortSym_eq_some_iff (x : Option (Σ k : ℕ, PortSym S n k))
    {k : ℕ} {σ : S k} :
    stripPortSym x = some ⟨k, σ⟩ ↔ x = some ⟨k, .sym σ⟩ := by
  cases x with
  | none => simp [stripPortSym]
  | some y =>
    rcases y with ⟨k', s⟩
    cases s with
    | sym σ' =>
      simp only [stripPortSym, Option.some.injEq, Sigma.mk.inj_iff]
      constructor
      · rintro ⟨rfl, hσ⟩
        cases hσ
        exact ⟨rfl, HEq.rfl⟩
      · rintro ⟨rfl, hσ⟩
        cases hσ
        exact ⟨rfl, HEq.rfl⟩
    | port i =>
      simp only [stripPortSym, reduceCtorEq, false_iff, Option.some.injEq, Sigma.mk.inj_iff]
      rintro ⟨rfl, h⟩
      cases h

private theorem stripPortSym_isSome_iff {t : PreTerm S n} (hno : ¬ HasPort t) (u : List ℕ) :
    (stripPortSym (t.label u)).isSome = true ↔ (t.label u).isSome = true := by
  cases h : t.label u with
  | none => simp [stripPortSym]
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | sym σ => simp [stripPortSym]
    | port i => exact False.elim (hno ⟨u, i, h⟩)

/-- A port-free pre-term converts canonically to a `RankedTree S`. -/
def toRankedTree (t : PreTerm S n) (hno : ¬ HasPort t) : RankedTree S where
  label u := stripPortSym (t.label u)
  root_isSome := (stripPortSym_isSome_iff hno []).mpr t.root_isSome
  children_iff u i := by
    rw [stripPortSym_isSome_iff hno (u ++ [i]), t.children_iff u i]
    constructor
    · rintro ⟨k, s, hu, hlt⟩
      cases s with
      | sym σ => exact ⟨k, σ, (stripPortSym_eq_some_iff (t.label u)).mpr hu, hlt⟩
      | port j => exact False.elim (hno ⟨u, j, hu⟩)
    · rintro ⟨k, σ, hu, hlt⟩
      exact ⟨k, .sym σ, (stripPortSym_eq_some_iff (t.label u)).mp hu, hlt⟩

/-- Label correspondence for `toRankedTree`. -/
theorem toRankedTree_label_eq {t : PreTerm S n} (hno : ¬ HasPort t) (u : List ℕ)
    {k : ℕ} {σ : S k} :
    (toRankedTree t hno).label u = some ⟨k, σ⟩ ↔ t.label u = some ⟨k, .sym σ⟩ := by
  unfold toRankedTree
  exact stripPortSym_eq_some_iff (t.label u)

/-- Node membership is preserved by `toRankedTree`. -/
theorem toRankedTree_isNode_iff {t : PreTerm S n} (hno : ¬ HasPort t) (u : List ℕ) :
    (toRankedTree t hno).IsNode u ↔ t.IsNode u := by
  unfold RankedTree.IsNode toRankedTree
  exact stripPortSym_isSome_iff hno u

/-- Subtrees of a port-free pre-term are port-free. -/
theorem not_hasPort_subtree {t : PreTerm S n} (hno : ¬ HasPort t) (u : List ℕ) (hu : t.IsNode u) :
    ¬ HasPort (t.subtree u hu) := by
  rintro ⟨w, i, hw⟩
  rw [RankedTree.subtree_label] at hw
  exact hno ⟨u ++ w, i, hw⟩

/-- `toRankedTree` commutes with taking subtrees. -/
theorem toRankedTree_subtree {t : PreTerm S n} (hno : ¬ HasPort t) (u : List ℕ) (hu : t.IsNode u) :
    (toRankedTree t hno).subtree u ((toRankedTree_isNode_iff hno u).mpr hu) =
      toRankedTree (t.subtree u hu) (not_hasPort_subtree hno u hu) := by
  ext w
  rw [RankedTree.subtree_label]
  cases h : t.label (u ++ w) with
  | none =>
    have h1 : (toRankedTree t hno).label (u ++ w) = none := by
      cases h2 : (toRankedTree t hno).label (u ++ w) with
      | none => rfl
      | some x =>
        rcases x with ⟨k, σ⟩
        have h3 := (toRankedTree_label_eq hno (u ++ w)).mp h2
        rw [h] at h3
        cases h3
    have h2 : (toRankedTree (t.subtree u hu) (not_hasPort_subtree hno u hu)).label w = none := by
      cases h3 : (toRankedTree (t.subtree u hu) (not_hasPort_subtree hno u hu)).label w with
      | none => rfl
      | some x =>
        rcases x with ⟨k, σ⟩
        have h4 := (toRankedTree_label_eq (not_hasPort_subtree hno u hu) w).mp h3
        rw [RankedTree.subtree_label, h] at h4
        cases h4
    rw [h1, h2]
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | sym σ =>
      rw [(toRankedTree_label_eq hno (u ++ w)).mpr h]
      rw [(toRankedTree_label_eq (not_hasPort_subtree hno u hu) w).mpr
        (by rw [RankedTree.subtree_label]; exact h)]
    | port i => exact False.elim (hno ⟨u ++ w, i, h⟩)

/-- Embed a `RankedTree S` as a port-free pre-term with `n` ports. -/
def ofRankedTree (n : ℕ) (t : RankedTree S) : PreTerm S n :=
  t.map (fun _ σ ↦ .sym σ)

/-- Label lookup in `ofRankedTree`. -/
@[simp]
theorem ofRankedTree_label (n : ℕ) (t : RankedTree S) (u : List ℕ) :
    (ofRankedTree n t).label u = (t.label u).map (fun x ↦ ⟨x.1, .sym x.2⟩) := by
  unfold ofRankedTree
  exact RankedTree.map_label _ t u

/-- An embedded `RankedTree` has no ports. -/
theorem not_hasPort_ofRankedTree (n : ℕ) (t : RankedTree S) :
    ¬ HasPort (ofRankedTree n t) := by
  rintro ⟨u, i, h⟩
  rw [ofRankedTree_label] at h
  cases ht : t.label u with
  | none => simp [ht] at h
  | some x =>
    rcases x with ⟨k, σ⟩
    simp only [ht, Option.map_some, Option.some.injEq] at h
    cases h

/-- Round-trip `toRankedTree (ofRankedTree n t) = t`. -/
@[simp]
theorem toRankedTree_ofRankedTree (n : ℕ) (t : RankedTree S) :
    toRankedTree (ofRankedTree n t) (not_hasPort_ofRankedTree n t) = t := by
  apply RankedTree.ext
  funext u
  cases h : t.label u with
  | none =>
    cases h2 : (toRankedTree (ofRankedTree n t) (not_hasPort_ofRankedTree n t)).label u with
    | none => rfl
    | some x =>
      rcases x with ⟨k, σ⟩
      have h3 := (toRankedTree_label_eq (not_hasPort_ofRankedTree n t) u).mp h2
      simp [h] at h3
  | some x =>
    rcases x with ⟨k, σ⟩
    exact (toRankedTree_label_eq (not_hasPort_ofRankedTree n t) u).mpr
      (by rw [ofRankedTree_label, h]; rfl)

/-- Round-trip `ofRankedTree n (toRankedTree t hno) = t`. -/
@[simp]
theorem ofRankedTree_toRankedTree {t : PreTerm S n} (hno : ¬ HasPort t) :
    ofRankedTree n (toRankedTree t hno) = t := by
  ext u
  rw [ofRankedTree_label]
  cases h : t.label u with
  | none =>
    cases h2 : (toRankedTree t hno).label u with
    | none => rfl
    | some x =>
      rcases x with ⟨k, σ⟩
      have h3 := (toRankedTree_label_eq hno u).mp h2
      rw [h] at h3
      cases h3
  | some x =>
    rcases x with ⟨k, s⟩
    cases s with
    | sym σ =>
      rw [(toRankedTree_label_eq hno u).mpr h]
      rfl
    | port i => exact False.elim (hno ⟨u, i, h⟩)

/-- A single-node pre-term consisting solely of port `i`. -/
def singlePort (i : Fin n) : PreTerm S n where
  label
    | [] => some ⟨0, .port i⟩
    | _ :: _ => none
  root_isSome := rfl
  children_iff u d := by
    cases u with
    | nil =>
      simp only [List.nil_append, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
        not_and]
      intro k σ h hlt
      injection h with hp
      cases hp
      exact Nat.not_lt_zero d hlt
    | cons a as =>
      simp

/-- Label lookup in `singlePort i` at the root. -/
@[simp]
theorem singlePort_label_nil (i : Fin n) :
    (singlePort (S := S) i).label [] = some ⟨0, .port i⟩ := by
  unfold singlePort
  rfl

/-- Non-root paths in `singlePort i` have label `none`. -/
@[simp]
theorem singlePort_label_cons (i : Fin n) (d : ℕ) (ds : List ℕ) :
    (singlePort (S := S) i).label (d :: ds) = none := by
  unfold singlePort
  rfl

/-- Any pre-term whose root is labeled by port `i` equals `singlePort i`. -/
theorem eq_singlePort_of_root_port {t : PreTerm S n} {i : Fin n}
    (h : t.label [] = some ⟨0, .port i⟩) : t = singlePort i := by
  apply RankedTree.ext
  funext u
  cases u with
  | nil => simp [h]
  | cons d ds =>
    have hnone := RankedTree.label_append_cons_of_rank_zero (u := []) h d ds
    rw [singlePort_label_cons]
    exact hnone

end PreTerm

/-- Elements of the ranked set $\mathsf{C} S$ of rank `n`: possibly infinite terms over `S`
with `n` ports, where every port in `Fin n` occurs at least once and the trivial single-port
rank-1 tree is excluded. -/
@[ext]
structure Clone (S : ℕ → Type u) (n : ℕ) : Type u where
  /-- The underlying pre-term tree over `S` with `n` ports. -/
  tree : PreTerm S n
  /-- Every port in `Fin n` appears at least once in `tree`. -/
  allPortsUsed : PreTerm.AllPortsUsed tree
  /-- The root of `tree` is not a port (equivalently, excludes the trivial rank-1 port term). -/
  root_not_port : PreTerm.RootNotPort tree

/-- Canonical equivalence between ranked trees over `S` (no ports) and rank-0 terms `Clone S 0`. -/
def rankedTreeEquivCloneZero (S : ℕ → Type u) : RankedTree S ≃ Clone S 0 where
  toFun t :=
    { tree := PreTerm.ofRankedTree 0 t
      allPortsUsed := fun i ↦ Fin.elim0 i
      root_not_port := fun i ↦ Fin.elim0 i }
  invFun t := PreTerm.toRankedTree t.tree (by rintro ⟨_, i, _⟩; exact Fin.elim0 i)
  left_inv t := by simp
  right_inv t := by
    apply Clone.ext
    exact PreTerm.ofRankedTree_toRankedTree (t := t.tree) (by rintro ⟨_, i, _⟩; exact Fin.elim0 i)

/-- The underlying pre-term of `rankedTreeEquivCloneZero S t` is `PreTerm.ofRankedTree 0 t`. -/
@[simp]
theorem rankedTreeEquivCloneZero_tree (S : ℕ → Type u) (t : RankedTree S) :
    (rankedTreeEquivCloneZero S t).tree = PreTerm.ofRankedTree 0 t := by
  unfold rankedTreeEquivCloneZero
  rfl

/-- Inverse of `rankedTreeEquivCloneZero S` returns `PreTerm.toRankedTree`. -/
theorem rankedTreeEquivCloneZero_symm_label (S : ℕ → Type u) (t : Clone S 0) (u : List ℕ)
    (k : ℕ) (σ : S k) :
    ((rankedTreeEquivCloneZero S).symm t).label u = some ⟨k, σ⟩ ↔
      t.tree.label u = some ⟨k, .sym σ⟩ := by
  have h : (rankedTreeEquivCloneZero S ((rankedTreeEquivCloneZero S).symm t)).tree = t.tree :=
    congrArg Clone.tree (Equiv.apply_symm_apply (rankedTreeEquivCloneZero S) t)
  rw [rankedTreeEquivCloneZero_tree] at h
  rw [← h, PreTerm.ofRankedTree_label]
  cases hl : ((rankedTreeEquivCloneZero S).symm t).label u with
  | none => simp
  | some x =>
    rcases x with ⟨k', σ'⟩
    simp only [Option.map_some, Option.some.injEq, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨rfl, hσ⟩
      cases hσ
      exact ⟨rfl, HEq.rfl⟩
    · rintro ⟨rfl, hσ⟩
      cases hσ
      exact ⟨rfl, HEq.rfl⟩

namespace Clone

variable {S : ℕ → Type u} {T : ℕ → Type v} {U : ℕ → Type w}

/-- Lift a rank-preserving function `f : RankedFun S T` to `Clone S → Clone T`. -/
def map (f : RankedFun S T) : RankedFun (Clone S) (Clone T) :=
  fun n t ↦
    { tree := PreTerm.map f n t.tree
      allPortsUsed := fun i ↦ by
        rcases t.allPortsUsed i with ⟨u, hu⟩
        exact ⟨u, by simp [hu]⟩
      root_not_port := fun i hi ↦ by
        rw [PreTerm.map_label] at hi
        cases h : t.tree.label [] with
        | none => simp [h] at hi
        | some x =>
          rcases x with ⟨k, s⟩
          cases s with
          | sym σ =>
            simp only [h, Option.map_some, PortSym.map_sym, Option.some.injEq,
              Sigma.mk.inj_iff] at hi
            rcases hi with ⟨rfl, hi⟩
            cases hi
          | port j => exact t.root_not_port j h }

/-- The underlying pre-term of `Clone.map f n t`. -/
@[simp]
theorem map_tree (f : RankedFun S T) (n : ℕ) (t : Clone S n) :
    (Clone.map f n t).tree = PreTerm.map f n t.tree := by
  unfold map
  rfl

/-- Functor identity law for `Clone.map`. -/
@[simp]
theorem map_id (n : ℕ) (t : Clone S n) : Clone.map (fun _ x ↦ x) n t = t := by
  apply Clone.ext
  rw [map_tree, PreTerm.map_id]

/-- Functor composition law for `Clone.map`. -/
theorem map_comp (f : RankedFun S T) (g : RankedFun T U) (n : ℕ) (t : Clone S n) :
    Clone.map g n (Clone.map f n t) = Clone.map (fun k x ↦ g k (f k x)) n t := by
  apply Clone.ext
  rw [map_tree, map_tree, PreTerm.map_comp, map_tree]

/-- The unit `η_S : S → C S`, sending a rank-`n` symbol `σ` to the height-1 term with root `σ`
and children labeled by ports `0, ..., n - 1`. -/
def eta : RankedFun S (Clone S) :=
  fun n σ ↦
    { tree :=
        { label := fun u ↦
            match u with
            | [] => some ⟨n, .sym σ⟩
            | [i] => if h : i < n then some ⟨0, .port ⟨i, h⟩⟩ else none
            | _ :: _ :: _ => none
          root_isSome := rfl
          children_iff := fun u i ↦ by
            cases u with
            | nil =>
              simp only [List.nil_append]
              split_ifs with h
              · simp only [Option.isSome_some, true_iff]
                exact ⟨n, .sym σ, rfl, h⟩
              · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
                intro k s heq hlt
                injection heq with hp
                cases hp
                exact h hlt
            | cons a as =>
              cases as with
              | nil =>
                simp only [List.cons_append, List.nil_append, Option.isSome_none,
                  Bool.false_eq_true, false_iff, not_exists, not_and]
                intro k s heq hlt
                split_ifs at heq with ha
                injection heq with hp
                cases hp
                exact Nat.not_lt_zero i hlt
              | cons b bs =>
                simp }
      allPortsUsed := fun i ↦ ⟨[i.1], by simp [i.2]⟩
      root_not_port := fun i h ↦ by cases h }

/-- Root label of `Clone.eta n σ`. -/
@[simp]
theorem eta_label_nil (n : ℕ) (σ : S n) :
    (Clone.eta n σ).tree.label [] = some ⟨n, .sym σ⟩ := by
  unfold eta
  rfl

/-- Child label of `Clone.eta n σ`. -/
@[simp]
theorem eta_label_singleton (n : ℕ) (σ : S n) (i : ℕ) :
    (Clone.eta n σ).tree.label [i] =
      if h : i < n then some ⟨0, .port ⟨i, h⟩⟩ else none := by
  unfold eta
  rfl

/-- Deeper paths in `Clone.eta n σ` have label `none`. -/
@[simp]
theorem eta_label_cons_cons (n : ℕ) (σ : S n) (a b : ℕ) (cs : List ℕ) :
    (Clone.eta n σ).tree.label (a :: b :: cs) = none := by
  unfold eta
  rfl

/-- Naturality of the unit `η`: `C f (η σ) = η (f σ)`. -/
theorem map_eta (f : RankedFun S T) (n : ℕ) (σ : S n) :
    Clone.map f n (Clone.eta n σ) = Clone.eta n (f n σ) := by
  apply Clone.ext
  ext u
  rw [map_tree, PreTerm.map_label]
  cases u with
  | nil => simp
  | cons a as =>
    cases as with
    | nil =>
      rw [eta_label_singleton, eta_label_singleton]
      split_ifs <;> simp
    | cons b bs =>
      simp

/-- Any `t : Clone S n` has a non-port root symbol. -/
theorem root_label_exists_sym {n : ℕ} (t : Clone S n) :
    ∃ (k : ℕ) (σ : S k), t.tree.label [] = some ⟨k, .sym σ⟩ := by
  have hr := (t.tree.isNode_iff_exists []).mp t.tree.isNode_nil
  rcases hr with ⟨k, s, hs⟩
  cases s with
  | sym σ => exact ⟨k, σ, hs⟩
  | port i => exact False.elim (t.root_not_port i hs)

end Clone

end Papers.arxiv_1804_06667
