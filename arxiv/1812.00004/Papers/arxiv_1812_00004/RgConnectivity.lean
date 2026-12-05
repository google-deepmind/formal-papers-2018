module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Papers.arxiv_1812_00004.DiagnosisModels
public import Papers.arxiv_1812_00004.HCNGraph

/-!
# $R^g$-Vertex-Connectivity of Hierarchical Cubic Networks

This module formalizes the exact $R^g$-vertex-connectivity formula
$$\kappa^g(\mathrm{HCN}_n) = 2^g (n + 1 - g)$$
for $1 \le n$ and $0 \le g \le n - 1$ on the $n$-dimensional hierarchical cubic network
`hcnGraph n` (`arXiv:1812.00004v1`), together with the underlying extremal neighborhood and
connectivity properties of the $n$-dimensional hypercube $Q_n$, under standard Lean axioms:

1. **Closed-neighborhood lower bound in $Q_n$**:
   `two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph`, showing by coordinate-slice
   induction that any nonempty subset $A \subseteq V(Q_n)$ of minimum internal degree at least
   $g$ ($g \le n$) satisfies $|N_{Q_n}[A]| \ge 2^g (n + 1 - g)$.
2. **Vertex connectivity of $Q_n$**:
   `preconnected_induce_compl_hypercubeGraph`, showing that removing fewer than $n$ vertices from
   $Q_n$ leaves a preconnected induced subgraph.
3. **Sharp lower bound on $R^g$-vertex-cuts in $\mathrm{HCN}_n$**:
   `two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph`, proving $|F| \ge 2^g (n + 1 - g)$ for every
   $R^g$-vertex-cut $F$ of $\mathrm{HCN}_n$ ($1 \le n$, $g \le n - 1$) by establishing a single
   giant fault-free component across all clusters with fewer than $n$ faults and bounding the
   cluster and crossing boundaries of any remaining component.
4. **Canonical $g$-subcube cut witness and exact $\kappa^g(\mathrm{HCN}_n)$**:
   `exists_externalNeighborSet_isRgVertexCut_hcnGraph`,
   `isLeast_ncard_isRgVertexCut_hcnGraph`, and `rgVertexConnectivity_hcnGraph`.

## Main declarations

* `Papers.arxiv_1812_00004.two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph`.
* `Papers.arxiv_1812_00004.preconnected_induce_compl_hypercubeGraph`.
* `Papers.arxiv_1812_00004.two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph`.
* `Papers.arxiv_1812_00004.exists_externalNeighborSet_isRgVertexCut_hcnGraph`.
* `Papers.arxiv_1812_00004.isLeast_ncard_isRgVertexCut_hcnGraph`.
* `Papers.arxiv_1812_00004.rgVertexConnectivity_hcnGraph`.
* `Papers.arxiv_1812_00004.rgVertexConnectivity_hcnGraph_witness`.

## Source correspondence

* `diagnosability.tex`:
  * Section 3, Lemma 5 (, line 181):
    `two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph`,
    `preconnected_induce_compl_hypercubeGraph`,
    `two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph`,
    `exists_externalNeighborSet_isRgVertexCut_hcnGraph`,
    `isLeast_ncard_isRgVertexCut_hcnGraph`,
    `rgVertexConnectivity_hcnGraph`.

## Formalization Notes

None.
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_1812_00004

/-! ### Closed-neighborhood partition and hypercube coordinate-slice helpers -/

private lemma setClosedNeighborSet_eq_union_externalNeighborSet {V : Type*} (G : SimpleGraph V)
    (A : Set V) : G.setClosedNeighborSet A = A ∪ G.externalNeighborSet A := by
  ext u
  rw [SimpleGraph.mem_setClosedNeighborSet, Set.mem_union, SimpleGraph.mem_externalNeighborSet_iff]
  by_cases hu : u ∈ A <;> simp [hu]

private lemma ncard_setClosedNeighborSet_eq_add_externalNeighborSet {V : Type*} [Finite V]
    (G : SimpleGraph V) (A : Set V) :
    (G.setClosedNeighborSet A).ncard = A.ncard + (G.externalNeighborSet A).ncard := by
  rw [setClosedNeighborSet_eq_union_externalNeighborSet,
    Set.ncard_union_eq (G.disjoint_externalNeighborSet A)]

private def consBit {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) b x

@[simp] private lemma consBit_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) : consBit b x 0 = b := rfl

@[simp] private lemma consBit_succ {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    consBit b x i.succ = x i := rfl

private lemma consBit_self_tail {n : ℕ} (z : Fin (n + 1) → Bool) :
    consBit (z 0) (Fin.tail z) = z := Fin.cons_self_tail z

private lemma consBit_injective {n : ℕ} (b : Bool) :
    Injective (consBit b : (Fin n → Bool) → (Fin (n + 1) → Bool)) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ

private lemma ncard_eq_add_preimage_consBit {n : ℕ} (S : Set (Fin (n + 1) → Bool)) :
    S.ncard = (consBit false ⁻¹' S).ncard + (consBit true ⁻¹' S).ncard := by
  have hpart : S = (consBit false '' (consBit false ⁻¹' S)) ∪
      (consBit true '' (consBit true ⁻¹' S)) := by
    ext z
    simp only [Set.mem_union, Set.mem_image, Set.mem_preimage]
    refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact hx⟩
    cases hz0 : z 0
    · have hc : consBit false (Fin.tail z) = z := by rw [← hz0]; exact consBit_self_tail z
      exact Or.inl ⟨Fin.tail z, hc.symm ▸ hz, hc⟩
    · have hc : consBit true (Fin.tail z) = z := by rw [← hz0]; exact consBit_self_tail z
      exact Or.inr ⟨Fin.tail z, hc.symm ▸ hz, hc⟩
  have hdisj : Disjoint (consBit false '' (consBit false ⁻¹' S))
      (consBit true '' (consBit true ⁻¹' S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩
    simpa using congrFun hEq 0
  conv_lhs => rw [hpart]
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ (consBit_injective false),
    Set.ncard_image_of_injective _ (consBit_injective true)]

private lemma hypercubeGraph_succ_adj_consBit_iff {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    (SimpleGraph.hypercubeGraph (n + 1)).Adj (consBit b x) (consBit b y) ↔
      (SimpleGraph.hypercubeGraph n).Adj x y := by
  simp only [SimpleGraph.hypercubeGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun ⟨j, hne, heq⟩ ↦ ⟨j.succ, hne, fun i hi ↦ ?_⟩⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨j, hne, fun k hk ↦ heq k.succ ((Fin.succ_injective n).ne hk)⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rfl
    · exact heq k fun hkj ↦ hi (congrArg Fin.succ hkj)

private lemma hypercubeGraph_succ_adj_consBit_not {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (SimpleGraph.hypercubeGraph (n + 1)).Adj (consBit b x) (consBit (!b) x) := by
  rw [SimpleGraph.hypercubeGraph_adj]
  refine ⟨0, by simp, fun j hj ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact (hj rfl).elim
  · rfl

private lemma eq_consBit_not_of_adj_of_zero_eq {n : ℕ} (b : Bool) (x : Fin n → Bool)
    {z : Fin (n + 1) → Bool}
    (hadj : (SimpleGraph.hypercubeGraph (n + 1)).Adj (consBit b x) z) (hz : z 0 = !b) :
    z = consBit (!b) x := by
  obtain ⟨i, _, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
  have hi : i = 0 := by
    by_contra h0
    have hEq0 := heq 0 (Ne.symm h0)
    rw [consBit_zero, hz] at hEq0
    exact Bool.not_ne_self b hEq0.symm
  subst hi
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · exact hz
  · exact (heq k.succ (Fin.succ_ne_zero k)).symm

private lemma ncard_neighborSet_consBit_inter_le {n : ℕ} (b : Bool) (A : Set (Fin (n + 1) → Bool))
    (x : Fin n → Bool) :
    ((SimpleGraph.hypercubeGraph (n + 1)).neighborSet (consBit b x) ∩ A).ncard ≤
      ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ (consBit b ⁻¹' A)).ncard +
        ({consBit (!b) x} ∩ A).ncard := by
  let Ssame := consBit b '' ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ (consBit b ⁻¹' A))
  let Sopp := {consBit (!b) x} ∩ A
  have hsub : (SimpleGraph.hypercubeGraph (n + 1)).neighborSet (consBit b x) ∩ A ⊆
      Ssame ∪ Sopp := by
    rintro z ⟨hadj, hzA⟩
    rcases Bool.eq_or_eq_not (z 0) b with hzb | hzb
    · have hcons : consBit b (Fin.tail z) = z := by rw [← hzb]; exact consBit_self_tail z
      refine Or.inl ⟨Fin.tail z, ⟨?_, hcons.symm ▸ hzA⟩, hcons⟩
      rw [SimpleGraph.mem_neighborSet, ← hypercubeGraph_succ_adj_consBit_iff b, hcons]
      exact hadj
    · exact Or.inr ⟨eq_consBit_not_of_adj_of_zero_eq b x hadj hzb, hzA⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le Ssame Sopp).trans_eq
    (by rw [Set.ncard_image_of_injective _ (consBit_injective b)]))

private lemma subset_preimage_consBit_setClosedNeighborSet {n : ℕ} (b : Bool)
    (A : Set (Fin (n + 1) → Bool)) :
    (SimpleGraph.hypercubeGraph n).setClosedNeighborSet (consBit b ⁻¹' A) ∪
      (consBit (!b) ⁻¹' A) ⊆
      consBit b ⁻¹' ((SimpleGraph.hypercubeGraph (n + 1)).setClosedNeighborSet A) := by
  intro x hx
  simp only [Set.mem_union, SimpleGraph.mem_setClosedNeighborSet, Set.mem_preimage] at hx ⊢
  rcases hx with (hxA | ⟨y, hyA, hadj⟩) | hxopp
  · exact Or.inl hxA
  · exact Or.inr ⟨consBit b y, hyA, (hypercubeGraph_succ_adj_consBit_iff b y x).mpr hadj⟩
  · exact Or.inr ⟨consBit (!b) x, hxopp, (hypercubeGraph_succ_adj_consBit_not b x).symm⟩

private lemma eq_univ_of_nonempty_of_degree_ge_hypercubeGraph {n : ℕ} {A : Set (Fin n → Bool)}
    (hA : A.Nonempty)
    (hdeg : ∀ x ∈ A, n ≤ ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ A).ncard) :
    A = Set.univ := by
  have hclosed : ∀ x ∈ A, ∀ y, (SimpleGraph.hypercubeGraph n).Adj x y → y ∈ A := by
    intro x hx y hadj
    by_contra hyA
    have hsub : insert y ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ A) ⊆
        (SimpleGraph.hypercubeGraph n).neighborSet x := fun z hz ↦
      (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ hadj) And.left
    have hcard_ins := Set.ncard_insert_of_notMem
      (s := (SimpleGraph.hypercubeGraph n).neighborSet x ∩ A) (fun h ↦ hyA h.2)
    have hle := Set.ncard_le_ncard hsub
    have hnbr : ((SimpleGraph.hypercubeGraph n).neighborSet x).ncard = n := by
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.degree_hypercubeGraph]
    have hx_deg := hdeg x hx
    omega
  obtain ⟨x₀, hx₀⟩ := hA
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨p⟩ := SimpleGraph.preconnected_hypercubeGraph n x₀ z
  have walk_mem : ∀ {u v : Fin n → Bool},
      (SimpleGraph.hypercubeGraph n).Walk u v → u ∈ A → v ∈ A := by
    intro u v q; induction q with
    | nil => exact id
    | @cons a b _ hab _ ih => exact fun ha ↦ ih (hclosed a ha b hab)
  exact walk_mem p hx₀

/-! ### Closed-neighborhood lower bound and vertex connectivity in $Q_n$ -/

/-- Every nonempty subset `A` of the $n$-dimensional hypercube $Q_n$ in which each vertex has at
least `g` (`g ≤ n`) neighbors inside `A` has closed neighborhood of size at least
$2^g (n + 1 - g)$. -/
theorem two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph {n g : ℕ} (hg : g ≤ n)
    {A : Set (Fin n → Bool)} (hA : A.Nonempty)
    (hdeg : ∀ x ∈ A, g ≤ ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ A).ncard) :
    2 ^ g * (n + 1 - g) ≤ ((SimpleGraph.hypercubeGraph n).setClosedNeighborSet A).ncard := by
  induction n generalizing g with
  | zero =>
    obtain rfl : g = 0 := Nat.eq_zero_of_le_zero hg
    obtain ⟨x, hx⟩ := hA
    have hx_mem : x ∈ (SimpleGraph.hypercubeGraph 0).setClosedNeighborSet A :=
      (SimpleGraph.mem_setClosedNeighborSet _ _ _).mpr (Or.inl hx)
    simpa using Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx_mem)
  | succ m ih =>
    rcases eq_or_lt_of_le hg with rfl | hlt
    · have huniv : A = Set.univ := eq_univ_of_nonempty_of_degree_ge_hypercubeGraph hA hdeg
      have hclosed_univ :
          (SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A = Set.univ := by
        rw [huniv]; ext x; simp [SimpleGraph.mem_setClosedNeighborSet]
      have hcard_univ : (Set.univ : Set (Fin (m + 1) → Bool)).ncard = 2 ^ (m + 1) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
      have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hclosed_univ, hcard_univ, hsub1, Nat.mul_one]
    · have hgm : g ≤ m := Nat.lt_succ_iff.mp hlt
      have hsplit := ncard_eq_add_preimage_consBit
        ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)
      have hone_empty : ∀ b : Bool, (consBit b ⁻¹' A).Nonempty →
          ¬ (consBit (!b) ⁻¹' A).Nonempty →
          2 ^ g * (m + 1 + 1 - g) ≤
            (consBit b ⁻¹' ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard +
              (consBit (!b) ⁻¹'
                ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard := by
        intro b hb hnotb
        have hdeg_b : ∀ x ∈ consBit b ⁻¹' A,
            g ≤ ((SimpleGraph.hypercubeGraph m).neighborSet x ∩ (consBit b ⁻¹' A)).ncard := by
          intro x hx
          have hmain := hdeg (consBit b x) hx
          have hle := ncard_neighborSet_consBit_inter_le b A x
          have hempty : {consBit (!b) x} ∩ A = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]
            rintro rfl hzA; exact hnotb ⟨x, hzA⟩
          have h0 : ({consBit (!b) x} ∩ A).ncard = 0 := by rw [hempty, Set.ncard_empty]
          omega
        have h1 : 2 ^ g * (m + 1 - g) ≤
            (consBit b ⁻¹' ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard :=
          (ih hgm hb hdeg_b).trans (Set.ncard_le_ncard
            (Set.subset_union_left.trans (subset_preimage_consBit_setClosedNeighborSet b A)))
        have h2 : 2 ^ g ≤ (consBit (!b) ⁻¹'
            ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard := by
          have hc := two_pow_le_ncard_of_degree_hypercubeGraph hb hdeg_b
          have hsub' : consBit b ⁻¹' A ⊆ consBit (!b) ⁻¹'
              ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A) := by
            simpa using Set.subset_union_right.trans
              (subset_preimage_consBit_setClosedNeighborSet (!b) A)
          exact hc.trans (Set.ncard_le_ncard hsub')
        have hsum_eq : 2 ^ g * (m + 1 + 1 - g) = 2 ^ g * (m + 1 - g) + 2 ^ g := by
          have hs : m + 1 + 1 - g = (m + 1 - g) + 1 := by omega
          rw [hs, Nat.mul_add, Nat.mul_one]
        omega
      by_cases hAf : (consBit false ⁻¹' A).Nonempty <;>
        by_cases hAt : (consBit true ⁻¹' A).Nonempty
      · rcases eq_or_ne g 0 with rfl | hg0
        · have hf : m + 1 ≤ (consBit false ⁻¹'
              ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard := by
            have h1 := ih (Nat.zero_le m) hAf (fun _ _ ↦ Nat.zero_le _)
            simp only [pow_zero, one_mul, Nat.sub_zero] at h1
            exact h1.trans (Set.ncard_le_ncard (Set.subset_union_left.trans
              (subset_preimage_consBit_setClosedNeighborSet false A)))
          have ht : m + 1 ≤ (consBit true ⁻¹'
              ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard := by
            have h1 := ih (Nat.zero_le m) hAt (fun _ _ ↦ Nat.zero_le _)
            simp only [pow_zero, one_mul, Nat.sub_zero] at h1
            exact h1.trans (Set.ncard_le_ncard (Set.subset_union_left.trans
              (subset_preimage_consBit_setClosedNeighborSet true A)))
          omega
        · have hslice : ∀ b : Bool, (consBit b ⁻¹' A).Nonempty →
              2 ^ (g - 1) * (m + 2 - g) ≤ (consBit b ⁻¹'
                ((SimpleGraph.hypercubeGraph (m + 1)).setClosedNeighborSet A)).ncard := by
            intro b hb
            have hdeg_b : ∀ x ∈ consBit b ⁻¹' A,
                g - 1 ≤ ((SimpleGraph.hypercubeGraph m).neighborSet x ∩
                  (consBit b ⁻¹' A)).ncard := by
              intro x hx
              have hmain := hdeg (consBit b x) hx
              have hle := ncard_neighborSet_consBit_inter_le b A x
              have hopp : ({consBit (!b) x} ∩ A).ncard ≤ 1 :=
                (Set.ncard_inter_le_ncard_left _ _).trans (by simp)
              omega
            have h1 := ih (by omega : g - 1 ≤ m) hb hdeg_b
            have hs : m + 1 - (g - 1) = m + 2 - g := by omega
            rw [hs] at h1
            exact h1.trans (Set.ncard_le_ncard (Set.subset_union_left.trans
              (subset_preimage_consBit_setClosedNeighborSet b A)))
          have hf := hslice false hAf
          have ht := hslice true hAt
          have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg0; simp [pow_succ']
          have hmul : 2 ^ g * (m + 1 + 1 - g) =
              2 ^ (g - 1) * (m + 2 - g) + 2 ^ (g - 1) * (m + 2 - g) := by
            have hs : m + 1 + 1 - g = m + 2 - g := rfl
            rw [hs, hpow]; ring
          omega
      · rw [hsplit]; exact hone_empty false hAf hAt
      · have h := hone_empty true hAt hAf
        rw [Bool.not_true] at h
        omega
      · have h0f : (consBit false ⁻¹' A).ncard = 0 := by
          rw [Set.not_nonempty_iff_eq_empty.mp hAf, Set.ncard_empty]
        have h0t : (consBit true ⁻¹' A).ncard = 0 := by
          rw [Set.not_nonempty_iff_eq_empty.mp hAt, Set.ncard_empty]
        have hcardA := ncard_eq_add_preimage_consBit A
        obtain ⟨x, hx⟩ := hA
        have hpos := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx)
        omega

private def induceSliceHom {n : ℕ} (b : Bool) (S : Set (Fin (n + 1) → Bool)) :
    (SimpleGraph.hypercubeGraph n).induce (consBit b ⁻¹' S)ᶜ →g
      (SimpleGraph.hypercubeGraph (n + 1)).induce Sᶜ where
  toFun u := ⟨consBit b u.1, u.2⟩
  map_rel' {_ _} hadj := (hypercubeGraph_succ_adj_consBit_iff b _ _).mpr hadj

private lemma reachable_to_slice_of_preimage_empty {n : ℕ} (b : Bool)
    {S : Set (Fin (n + 1) → Bool)} (hemp : consBit b ⁻¹' S = ∅) (u : ↥Sᶜ) :
    ∃ (x : Fin n → Bool) (hx : consBit b x ∈ Sᶜ),
      ((SimpleGraph.hypercubeGraph (n + 1)).induce Sᶜ).Reachable u ⟨consBit b x, hx⟩ := by
  have hx_mem : ∀ x : Fin n → Bool, consBit b x ∈ Sᶜ :=
    fun x hxS ↦ (Set.notMem_empty x) (hemp ▸ hxS)
  refine ⟨Fin.tail u.1, hx_mem (Fin.tail u.1), ?_⟩
  rcases Bool.eq_or_eq_not (u.1 0) b with hub | hub
  · have hval : u.1 = consBit b (Fin.tail u.1) := by rw [← hub, consBit_self_tail]
    have hEq : u = ⟨consBit b (Fin.tail u.1), hx_mem (Fin.tail u.1)⟩ := Subtype.ext hval
    exact hEq ▸ SimpleGraph.Reachable.refl _
  · have hcons : consBit (!b) (Fin.tail u.1) = u.1 := by rw [← hub, consBit_self_tail]
    have hadj : (SimpleGraph.hypercubeGraph (n + 1)).Adj
        (consBit (!b) (Fin.tail u.1)) (consBit b (Fin.tail u.1)) := by
      simpa using hypercubeGraph_succ_adj_consBit_not (!b) (Fin.tail u.1)
    rw [hcons] at hadj
    exact SimpleGraph.Adj.reachable hadj

private lemma preconnected_induce_compl_hypercubeGraph_succ_of_preimage_empty {n : ℕ} (b : Bool)
    {S : Set (Fin (n + 1) → Bool)} (hemp : consBit b ⁻¹' S = ∅) :
    ((SimpleGraph.hypercubeGraph (n + 1)).induce Sᶜ).Preconnected := by
  have hx_mem : ∀ x : Fin n → Bool, consBit b x ∈ Sᶜ :=
    fun x hxS ↦ (Set.notMem_empty x) (hemp ▸ hxS)
  let f : SimpleGraph.hypercubeGraph n →g (SimpleGraph.hypercubeGraph (n + 1)).induce Sᶜ :=
    { toFun := fun x ↦ ⟨consBit b x, hx_mem x⟩
      map_rel' := fun {_ _} hadj ↦ (hypercubeGraph_succ_adj_consBit_iff b _ _).mpr hadj }
  intro u v
  obtain ⟨x, _, hu⟩ := reachable_to_slice_of_preimage_empty b hemp u
  obtain ⟨y, _, hv⟩ := reachable_to_slice_of_preimage_empty b hemp v
  exact hu.trans ((((SimpleGraph.preconnected_hypercubeGraph n) x y).map f).trans hv.symm)

/-- Removing fewer than `n` vertices from the $n$-dimensional hypercube $Q_n$ leaves a preconnected
induced subgraph ($\kappa(Q_n) = n$). -/
theorem preconnected_induce_compl_hypercubeGraph {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : S.ncard < n) :
    ((SimpleGraph.hypercubeGraph n).induce Sᶜ).Preconnected := by
  induction n with
  | zero => omega
  | succ d ih =>
    have hsplit := ncard_eq_add_preimage_consBit S
    by_cases hf : (consBit false ⁻¹' S).ncard < d
    · by_cases ht : (consBit true ⁻¹' S).ncard < d
      · have hpf := ih hf
        have hpt := ih ht
        have hunion_lt : ((consBit false ⁻¹' S) ∪ (consBit true ⁻¹' S)).ncard < 2 ^ d := by
          have hle := Set.ncard_union_le (consBit false ⁻¹' S) (consBit true ⁻¹' S)
          have hpow : d < 2 ^ d := Nat.lt_two_pow_self
          omega
        have hne_univ : (consBit false ⁻¹' S) ∪ (consBit true ⁻¹' S) ≠ Set.univ := by
          intro hEq
          rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card] at hunion_lt
          simp at hunion_lt
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hne_univ
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx₀
        let uf₀ : ↥Sᶜ := ⟨consBit false x₀, hx₀.1⟩
        let ut₀ : ↥Sᶜ := ⟨consBit true x₀, hx₀.2⟩
        have hbridge : ((SimpleGraph.hypercubeGraph (d + 1)).induce Sᶜ).Reachable uf₀ ut₀ :=
          SimpleGraph.Adj.reachable (hypercubeGraph_succ_adj_consBit_not false x₀)
        have hreach_uf₀ : ∀ u : ↥Sᶜ,
            ((SimpleGraph.hypercubeGraph (d + 1)).induce Sᶜ).Reachable u uf₀ := by
          intro u
          cases hu0 : u.1 0
          · have hcons : consBit false (Fin.tail u.1) = u.1 := by
              rw [← hu0]; exact consBit_self_tail u.1
            have htail : Fin.tail u.1 ∈ (consBit false ⁻¹' S)ᶜ := hcons.symm ▸ u.2
            have h1 := (hpf ⟨Fin.tail u.1, htail⟩ ⟨x₀, hx₀.1⟩).map (induceSliceHom false S)
            have hu_eq : induceSliceHom false S ⟨Fin.tail u.1, htail⟩ = u := Subtype.ext hcons
            rwa [hu_eq] at h1
          · have hcons : consBit true (Fin.tail u.1) = u.1 := by
              rw [← hu0]; exact consBit_self_tail u.1
            have htail : Fin.tail u.1 ∈ (consBit true ⁻¹' S)ᶜ := hcons.symm ▸ u.2
            have h1 := (hpt ⟨Fin.tail u.1, htail⟩ ⟨x₀, hx₀.2⟩).map (induceSliceHom true S)
            have hu_eq : induceSliceHom true S ⟨Fin.tail u.1, htail⟩ = u := Subtype.ext hcons
            rw [hu_eq] at h1
            exact h1.trans hbridge.symm
        exact fun u v ↦ (hreach_uf₀ u).trans (hreach_uf₀ v).symm
      · exact preconnected_induce_compl_hypercubeGraph_succ_of_preimage_empty false
          ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
    · exact preconnected_induce_compl_hypercubeGraph_succ_of_preimage_empty true
        ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))

/-! ### Lower bound on $R^g$-vertex-cuts of $\mathrm{HCN}_n$ -/

private lemma eq_or_eq_bitCompl_fin_one (p q : Fin 1 → Bool) :
    p = q ∨ p = bitCompl q := by
  by_cases h0 : p 0 = q 0
  · exact Or.inl (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
  · refine Or.inr (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0, bitCompl_apply]
    cases hp : p 0 <;> cases hq : q 0 <;> simp_all

private lemma preconnected_induce_compl_singleton_hcnGraph_one
    (w : (Fin 1 → Bool) × (Fin 1 → Bool)) :
    ((hcnGraph 1).induce ({w} : Set ((Fin 1 → Bool) × (Fin 1 → Bool)))ᶜ).Preconnected := by
  rcases w with ⟨x, y⟩
  let v₁ : (Fin 1 → Bool) × (Fin 1 → Bool) := (x, bitCompl y)
  let v₂ : (Fin 1 → Bool) × (Fin 1 → Bool) := hcnOutsideNeighbor v₁
  let v₃ : (Fin 1 → Bool) × (Fin 1 → Bool) := (v₂.1, bitCompl v₂.2)
  have hne_compl : ∀ p : Fin 1 → Bool, bitCompl p ≠ p := bitCompl_ne_self (by decide : 1 ≤ 1)
  have hv₁_ne : v₁ ≠ (x, y) := fun h ↦ hne_compl y (Prod.mk.inj h).2
  have hv₂_fst : v₂.1 = bitCompl x := by
    rcases eq_or_eq_bitCompl_fin_one y x with hyx | hyx
    · subst hyx
      have hne : y ≠ bitCompl y := (hne_compl y).symm
      change (hcnOutsideNeighbor (y, bitCompl y)).1 = bitCompl y
      rw [hcnOutsideNeighbor_of_ne (u := (y, bitCompl y)) hne]
    · have hby : bitCompl y = x := by rw [hyx, bitCompl_bitCompl]
      change (hcnOutsideNeighbor (x, bitCompl y)).1 = bitCompl x
      rw [hby, hcnOutsideNeighbor_of_eq rfl]
  have hv₂_ne : v₂ ≠ (x, y) := fun h ↦ hne_compl x (hv₂_fst ▸ congrArg Prod.fst h)
  have hv₃_ne : v₃ ≠ (x, y) := fun h ↦ by
    have h1 : v₂.1 = x := congrArg Prod.fst h
    exact hne_compl x (hv₂_fst ▸ h1)
  let u₁ : ↥({(x, y)} : Set _)ᶜ := ⟨v₁, hv₁_ne⟩
  let u₂ : ↥({(x, y)} : Set _)ᶜ := ⟨v₂, hv₂_ne⟩
  let u₃ : ↥({(x, y)} : Set _)ᶜ := ⟨v₃, hv₃_ne⟩
  have hadj₁₂ : ((hcnGraph 1).induce ({(x, y)} : Set _)ᶜ).Adj u₁ u₂ :=
    adj_hcnOutsideNeighbor (by decide : 1 ≤ 1) v₁
  have hadj₂₃ : ((hcnGraph 1).induce ({(x, y)} : Set _)ᶜ).Adj u₂ u₃ :=
    Or.inl ⟨rfl, ⟨0, (Bool.not_ne_self _).symm, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩⟩
  have hreach_u₂ : ∀ z : ↥({(x, y)} : Set _)ᶜ,
      ((hcnGraph 1).induce ({(x, y)} : Set _)ᶜ).Reachable z u₂ := by
    rintro ⟨⟨z₁, z₂⟩, hz⟩
    rcases eq_or_eq_bitCompl_fin_one z₁ x with rfl | hz₁
    · rcases eq_or_eq_bitCompl_fin_one z₂ y with rfl | hz₂
      · exact (hz rfl).elim
      · have hEq : (⟨(z₁, z₂), hz⟩ : ↥({(z₁, y)} : Set _)ᶜ) = u₁ :=
          Subtype.ext (Prod.ext rfl hz₂)
        rw [hEq]; exact hadj₁₂.reachable
    · have hz₁' : z₁ = v₂.1 := hz₁.trans hv₂_fst.symm
      rcases eq_or_eq_bitCompl_fin_one z₂ v₂.2 with hz₂ | hz₂
      · have hEq : (⟨(z₁, z₂), hz⟩ : ↥({(x, y)} : Set _)ᶜ) = u₂ :=
          Subtype.ext (Prod.ext hz₁' hz₂)
        rw [hEq]
      · have hEq : (⟨(z₁, z₂), hz⟩ : ↥({(x, y)} : Set _)ᶜ) = u₃ :=
          Subtype.ext (Prod.ext hz₁' hz₂)
        rw [hEq]; exact hadj₂₃.symm.reachable
  exact fun a b ↦ (hreach_u₂ a).trans (hreach_u₂ b).symm

private lemma two_le_ncard_of_isRgVertexCut_hcnGraph_one {g : ℕ}
    {F : Set ((Fin 1 → Bool) × (Fin 1 → Bool))} (hF : IsRgVertexCut (hcnGraph 1) g F) :
    2 ≤ F.ncard := by
  by_contra hlt
  have hle : F.ncard ≤ 1 := by omega
  rcases eq_or_lt_of_le hle with h1 | h0
  · obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp h1
    exact hF.not_preconnected (preconnected_induce_compl_singleton_hcnGraph_one w)
  · have hemp : F = ∅ := (Set.ncard_eq_zero (Set.toFinite F)).mp (Nat.lt_one_iff.mp h0)
    subst hemp
    let f : hcnGraph 1 →g (hcnGraph 1).induce (∅ : Set _)ᶜ :=
      { toFun := fun u ↦ ⟨u, Set.notMem_empty u⟩
        map_rel' := fun {_ _} hadj ↦ hadj }
    exact hF.not_preconnected fun u v ↦ ((connected_hcnGraph 1).preconnected u.1 v.1).map f

private lemma two_pow_mul_le_two_pow {n g : ℕ} (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    2 ^ g * (n + 1 - g) ≤ 2 ^ n := by
  let d := n - 1 - g
  have hn_eq : n = g + (d + 1) := by omega
  have hsub : n + 1 - g = d + 2 := by omega
  have hd : d + 2 ≤ 2 ^ (d + 1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    2 ^ g * (n + 1 - g) = 2 ^ g * (d + 2) := by rw [hsub]
    _ ≤ 2 ^ g * 2 ^ (d + 1) := Nat.mul_le_mul_left (2 ^ g) hd
    _ = 2 ^ n := by rw [← pow_add, ← hn_eq]

private lemma ncard_fst_mem_finset_eq_sum {n : ℕ}
    (S : Set ((Fin n → Bool) × (Fin n → Bool))) (W : Finset (Fin n → Bool)) :
    {u ∈ S | u.1 ∈ W}.ncard = ∑ x ∈ W, {y : Fin n → Bool | (x, y) ∈ S}.ncard := by
  classical
  have hEq : {u ∈ S | u.1 ∈ W} =
      ((W.biUnion fun x ↦ ({y : Fin n → Bool | (x, y) ∈ S}.toFinset).image (Prod.mk x)) :
        Set ((Fin n → Bool) × (Fin n → Bool))) := by
    ext ⟨x, y⟩; simp
  have hdisj : (W : Set (Fin n → Bool)).PairwiseDisjoint
      (fun x ↦ ({y : Fin n → Bool | (x, y) ∈ S}.toFinset).image (Prod.mk x)) := by
    intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨_, -, hEq₂⟩ := Finset.mem_image.mp hu₂
    exact hne (Prod.mk.inj hEq₂).1.symm
  rw [hEq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinj : Injective (Prod.mk x : (Fin n → Bool) → _) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset, Set.coe_toFinset]

private lemma reachable_induce_compl_hcnGraph_same_cluster {n : ℕ}
    {F : Set ((Fin n → Bool) × (Fin n → Bool))} {x : Fin n → Bool}
    (hx : {y : Fin n → Bool | (x, y) ∈ F}.ncard < n)
    {y₁ y₂ : Fin n → Bool} (hy₁ : (x, y₁) ∈ Fᶜ) (hy₂ : (x, y₂) ∈ Fᶜ) :
    ((hcnGraph n).induce Fᶜ).Reachable ⟨(x, y₁), hy₁⟩ ⟨(x, y₂), hy₂⟩ := by
  let emb : (SimpleGraph.hypercubeGraph n).induce {y : Fin n → Bool | (x, y) ∈ F}ᶜ →g
      (hcnGraph n).induce Fᶜ :=
    { toFun := fun y ↦ ⟨(x, y.1), y.2⟩
      map_rel' := fun {_ _} hadj ↦ Or.inl ⟨rfl, hadj⟩ }
  exact ((preconnected_induce_compl_hypercubeGraph hx) ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).map emb

private lemma reachable_all_low_fault_clusters {n : ℕ} (hn : 2 ≤ n)
    {F : Set ((Fin n → Bool) × (Fin n → Bool))} (hF_lt : F.ncard < 2 ^ n)
    {x₀ : Fin n → Bool} (hx₀ : {y : Fin n → Bool | (x₀, y) ∈ F}.ncard < n)
    {y₀ : Fin n → Bool} (hy₀ : (x₀, y₀) ∈ Fᶜ)
    {x : Fin n → Bool} (hx : {y : Fin n → Bool | (x, y) ∈ F}.ncard < n)
    {y : Fin n → Bool} (hy : (x, y) ∈ Fᶜ) :
    ((hcnGraph n).induce Fᶜ).Reachable ⟨(x₀, y₀), hy₀⟩ ⟨(x, y), hy⟩ := by
  classical
  have hn1 : 1 ≤ n := by omega
  let u₀ : ↥Fᶜ := ⟨(x₀, y₀), hy₀⟩
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter fun w ↦ {z : Fin n → Bool | (w, z) ∈ F}.ncard < n
  let J : Finset (Fin n → Bool) := Finset.univ \ U
  have hUJ_disj : Disjoint U J := Finset.disjoint_sdiff
  have hUJ_card : #U + #J = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hUJ_disj,
      Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    simp
  let U₁ : Finset (Fin n → Bool) := U.filter fun w ↦
    ∃ (z : Fin n → Bool) (hz : (w, z) ∈ Fᶜ), ((hcnGraph n).induce Fᶜ).Reachable u₀ ⟨(w, z), hz⟩
  let U₂ : Finset (Fin n → Bool) := U \ U₁
  have hU₁₂_disj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
  have hU₁₂_union : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset (Finset.filter_subset _ U)
  have hU₁₂_card : #U₁ + #U₂ = #U := by
    rw [← Finset.card_union_of_disjoint hU₁₂_disj, hU₁₂_union]
  have hx₀_U₁ : x₀ ∈ U₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩, y₀, hy₀, SimpleGraph.Reachable.refl u₀⟩
  have hU₁_pos : 1 ≤ #U₁ := Finset.one_le_card.mpr ⟨x₀, hx₀_U₁⟩
  have hreach_of_mem_U₁ : ∀ {w : Fin n → Bool}, w ∈ U₁ →
      ∀ (z : Fin n → Bool) (hz : (w, z) ∈ Fᶜ),
        ((hcnGraph n).induce Fᶜ).Reachable u₀ ⟨(w, z), hz⟩ := by
    intro w hw z hz
    obtain ⟨hwU, z', hz', hr⟩ := Finset.mem_filter.mp hw
    exact hr.trans (reachable_induce_compl_hcnGraph_same_cluster
      (Finset.mem_filter.mp hwU).2 hz' hz)
  by_cases hU₂_empty : U₂ = ∅
  · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hxU₁ : x ∈ U₁ := by
      have : x ∈ U₁ ∪ U₂ := hU₁₂_union.symm ▸ hxU
      simpa [hU₂_empty] using this
    exact hreach_of_mem_U₁ hxU₁ y hy
  · exfalso
    have hU₂_ne : U₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU₂_empty
    have hU₂_pos : 1 ≤ #U₂ := Finset.one_le_card.mpr hU₂_ne
    have hcross_hit : ∀ {w₁ w₂ : Fin n → Bool}, w₁ ∈ U₁ → w₂ ∈ U₂ →
        (w₁, w₂) ∈ F ∨ (w₂, w₁) ∈ F := by
      intro w₁ w₂ hw₁ hw₂
      by_contra hnot
      obtain ⟨h1, h2⟩ := not_or.mp hnot
      have hwne : w₁ ≠ w₂ := fun hEq ↦ Finset.disjoint_left.mp hU₁₂_disj hw₁ (hEq ▸ hw₂)
      have hadj : ((hcnGraph n).induce Fᶜ).Adj ⟨(w₁, w₂), h1⟩ ⟨(w₂, w₁), h2⟩ :=
        (hcnGraph_adj_iff_of_one_le hn1).mpr
          (Or.inr (hcnOutsideNeighbor_of_ne (u := (w₁, w₂)) hwne).symm)
      have hr2 := (hreach_of_mem_U₁ hw₁ w₂ h1).trans hadj.reachable
      exact (Finset.mem_sdiff.mp hw₂).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw₂).1, w₁, h2, hr2⟩)
    let hit : (Fin n → Bool) × (Fin n → Bool) → Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      fun p ↦ {(p.1, p.2), (p.2, p.1)} ∩ F.toFinset
    have hhit_disj : ((U₁ ×ˢ U₂ : Finset _) : Set _).PairwiseDisjoint hit := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hne
      obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp₂
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      have hq₁_pair := (Finset.mem_inter.mp hq₁).1
      have hq₂_pair := (Finset.mem_inter.mp hq₂).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_pair hq₂_pair
      rcases hq₁_pair with rfl | rfl <;> rcases hq₂_pair with hEq | hEq
      · exact hne hEq
      · exact Finset.disjoint_left.mp hU₁₂_disj ha₁ ((Prod.mk.inj hEq).1 ▸ hb₂)
      · exact Finset.disjoint_left.mp hU₁₂_disj ha₂ ((Prod.mk.inj hEq).1.symm ▸ hb₁)
      · exact hne (Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1)
    let F_offU : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      F.toFinset.filter fun q ↦ q.1 ∈ U ∧ q.1 ≠ q.2
    have hhit_sub : (U₁ ×ˢ U₂).biUnion hit ⊆ F_offU := by
      intro q hq
      obtain ⟨⟨a, b⟩, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      have hab : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hU₁₂_disj ha (hEq ▸ hb)
      obtain ⟨hq_pair, hqF⟩ := Finset.mem_inter.mp hqp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_pair
      rcases hq_pair with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hqF, (Finset.mem_filter.mp ha).1, hab⟩
      · exact Finset.mem_filter.mpr ⟨hqF, (Finset.mem_sdiff.mp hb).1, hab.symm⟩
    have hoff_ge : #U₁ * #U₂ ≤ #F_offU := by
      calc
        #U₁ * #U₂ = ∑ _p ∈ U₁ ×ˢ U₂, 1 := by simp [Finset.card_product]
        _ ≤ ∑ p ∈ U₁ ×ˢ U₂, #(hit p) := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          rcases hcross_hit ha hb with h1 | h2
          · exact Finset.one_le_card.mpr
              ⟨(p.1, p.2), Finset.mem_inter.mpr ⟨by simp, Set.mem_toFinset.mpr h1⟩⟩
          · exact Finset.one_le_card.mpr
              ⟨(p.2, p.1), Finset.mem_inter.mpr ⟨by simp, Set.mem_toFinset.mpr h2⟩⟩
        _ = #((U₁ ×ˢ U₂).biUnion hit) := (Finset.card_biUnion hhit_disj).symm
        _ ≤ #F_offU := Finset.card_le_card hhit_sub
    have hmul_ge_sum : #U₁ + #U₂ ≤ #U₁ * #U₂ + 1 := by
      obtain ⟨c₁, hc₁⟩ : ∃ c₁, #U₁ = c₁ + 1 := ⟨#U₁ - 1, by omega⟩
      obtain ⟨c₂, hc₂⟩ : ∃ c₂, #U₂ = c₂ + 1 := ⟨#U₂ - 1, by omega⟩
      rw [hc₁, hc₂]; nlinarith
    by_cases hJ_ne : J.Nonempty
    · have hJ_pos : 1 ≤ #J := Finset.one_le_card.mpr hJ_ne
      have hFU_ge : #F_offU ≤ {q ∈ F | q.1 ∈ U}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard fun q hq ↦ by
          simp only [F_offU, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at hq
          exact ⟨hq.1, hq.2.1⟩
      have hFJ_ge : #J * n ≤ {q ∈ F | q.1 ∈ J}.ncard := by
        rw [ncard_fst_mem_finset_eq_sum F J]
        calc
          #J * n = ∑ _w ∈ J, n := by simp
          _ ≤ ∑ w ∈ J, {z : Fin n → Bool | (w, z) ∈ F}.ncard := Finset.sum_le_sum fun w hw ↦ by
            have hwU : w ∉ U := (Finset.mem_sdiff.mp hw).2
            by_contra hlt_n
            exact hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.lt_of_not_ge hlt_n⟩)
      have hFUJ_disj : Disjoint {q ∈ F | q.1 ∈ U} {q ∈ F | q.1 ∈ J} :=
        Set.disjoint_left.mpr fun _ hqU hqJ ↦ Finset.disjoint_left.mp hUJ_disj hqU.2 hqJ.2
      have hFUJ_le : {q ∈ F | q.1 ∈ U}.ncard + {q ∈ F | q.1 ∈ J}.ncard ≤ F.ncard := by
        rw [← Set.ncard_union_eq hFUJ_disj]
        exact Set.ncard_le_ncard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
      have hJn : #J * 2 ≤ #J * n := Nat.mul_le_mul_left #J hn
      omega
    · have hJ_empty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ_ne
      have hJ_zero : #J = 0 := by simp [hJ_empty]
      have hU_all : ∀ w : Fin n → Bool, w ∈ U₁ ∪ U₂ := fun w ↦ by
        rw [hU₁₂_union]
        by_contra hwU
        have hwJ : w ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩
        simp [hJ_empty] at hwJ
      by_cases hex_compl : ∃ w ∈ U₁, bitCompl w ∈ U₂
      · obtain ⟨w, hw₁, hbw₂⟩ := hex_compl
        have hdiag_hit : (w, w) ∈ F ∨ (bitCompl w, bitCompl w) ∈ F := by
          by_contra hnot
          obtain ⟨h1, h2⟩ := not_or.mp hnot
          have hadj : ((hcnGraph n).induce Fᶜ).Adj ⟨(w, w), h1⟩ ⟨(bitCompl w, bitCompl w), h2⟩ :=
            (hcnGraph_adj_iff_of_one_le hn1).mpr
              (Or.inr (hcnOutsideNeighbor_of_eq (u := (w, w)) rfl).symm)
          have hr2 := (hreach_of_mem_U₁ hw₁ w h1).trans hadj.reachable
          exact (Finset.mem_sdiff.mp hbw₂).2 (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hbw₂).1, bitCompl w, h2, hr2⟩)
        let F_diag : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
          F.toFinset.filter fun q ↦ q.1 = q.2
        have hdiag_pos : 1 ≤ #F_diag := by
          rcases hdiag_hit with hd | hd
          · exact Finset.one_le_card.mpr
              ⟨(w, w), Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hd, rfl⟩⟩
          · exact Finset.one_le_card.mpr
              ⟨(bitCompl w, bitCompl w), Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hd, rfl⟩⟩
        have hdisj_od : Disjoint F_offU F_diag := Finset.disjoint_left.mpr fun _ hq1 hq2 ↦
          (Finset.mem_filter.mp hq1).2.2 (Finset.mem_filter.mp hq2).2
        have hunion_le : #F_offU + #F_diag ≤ F.ncard := by
          rw [← Finset.card_union_of_disjoint hdisj_od, Set.ncard_eq_toFinset_card']
          exact Finset.card_le_card
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        omega
      · push Not at hex_compl
        have hcompl_U₁ : ∀ w ∈ U₁, bitCompl w ∈ U₁ := fun w hw₁ ↦
          (Finset.mem_union.mp (hU_all (bitCompl w))).resolve_right (hex_compl w hw₁)
        have hcompl_U₂ : ∀ w ∈ U₂, bitCompl w ∈ U₂ := fun w hw₂ ↦
          (Finset.mem_union.mp (hU_all (bitCompl w))).resolve_left fun hbw₁ ↦
            Finset.disjoint_left.mp hU₁₂_disj (by simpa using hcompl_U₁ (bitCompl w) hbw₁) hw₂
        have htwo_U₁ : 2 ≤ #U₁ := Finset.one_lt_card_iff.mpr
          ⟨x₀, bitCompl x₀, hx₀_U₁, hcompl_U₁ x₀ hx₀_U₁, (bitCompl_ne_self hn1 x₀).symm⟩
        obtain ⟨z₀, hz₀⟩ := hU₂_ne
        have htwo_U₂ : 2 ≤ #U₂ := Finset.one_lt_card_iff.mpr
          ⟨z₀, bitCompl z₀, hz₀, hcompl_U₂ z₀ hz₀, (bitCompl_ne_self hn1 z₀).symm⟩
        have hmul_two : 2 * (#U₁ + #U₂) ≤ #U₁ * #U₂ + 4 := by
          obtain ⟨d₁, hd₁⟩ : ∃ d₁, #U₁ = d₁ + 2 := ⟨#U₁ - 2, by omega⟩
          obtain ⟨d₂, hd₂⟩ : ∃ d₂, #U₂ = d₂ + 2 := ⟨#U₂ - 2, by omega⟩
          rw [hd₁, hd₂]; nlinarith
        have hpow4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
        have hoff_le_F : #F_offU ≤ F.ncard := by
          rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card (Finset.filter_subset _ _)
        omega

private lemma two_pow_mul_le_of_cluster_bounds {n g k Fcard : ℕ}
    (hn : 2 ≤ n) (hg : g ≤ n - 1) (hk : 2 ≤ k) (hkn : k * n ≤ Fcard)
    (hM : 2 ≤ g → k * (2 ^ (g - 1) * (n + 2 - g) - k) ≤ Fcard) :
    2 ^ g * (n + 1 - g) ≤ Fcard := by
  by_cases hg2 : 2 ≤ g
  · by_contra hlt
    let M := 2 ^ (g - 1) * (n + 2 - g)
    let T := 2 ^ g * (n + 1 - g)
    have hF_lt : Fcard < T := Nat.lt_of_not_ge hlt
    have hkM_le : k * (M - k) ≤ Fcard := hM hg2
    have hpow_g : 2 ^ g = 2 * 2 ^ (g - 1) := by
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩; simp [pow_succ']
    have h2M : 2 * M = T + 2 ^ g := by
      dsimp only [M, T]
      have hsub : n + 2 - g = (n + 1 - g) + 1 := by omega
      rw [hsub, hpow_g]; ring
    have hpow4_g : 4 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hg2
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hM_ge6 : 6 ≤ M := by
        have h1 : 2 ^ 1 ≤ 2 ^ (g - 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ g - 1)
        have h2 : 3 ≤ n + 2 - g := by omega
        dsimp only [M]; nlinarith
      omega
    · have h3n_le : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk3
      have hM_ge9 : 9 ≤ M := by
        rcases eq_or_lt_of_le hg2 with rfl | hg3
        · have hT2 : T = 4 * (n - 1) := by
            dsimp only [T]
            have : n + 1 - 2 = n - 1 := by omega
            rw [this]; ring
          have hn5 : 5 ≤ n := by omega
          have hM2 : M = 2 * n := by
            dsimp only [M]
            have : n + 2 - 2 = n := by omega
            rw [this]; ring
          omega
        · have h1 : 2 ^ 2 ≤ 2 ^ (g - 1) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ g - 1)
          have h2 : 3 ≤ n + 2 - g := by omega
          dsimp only [M]; nlinarith
      have h3k_le : 3 * k ≤ k * n :=
        Nat.mul_comm 3 k ▸ Nat.mul_le_mul_left k (by omega : 3 ≤ n)
      have hk_le_M3 : k ≤ M - 3 := by omega
      have hkM_ge : 3 * (M - 3) ≤ k * (M - k) := by
        obtain ⟨d₁, hd₁⟩ : ∃ d₁, k = 3 + d₁ := ⟨k - 3, by omega⟩
        obtain ⟨d₂, hd₂⟩ : ∃ d₂, M - k = 3 + d₂ := ⟨M - k - 3, by omega⟩
        have hM3 : M - 3 = 3 + d₁ + d₂ := by omega
        rw [hM3, hd₂, hd₁]; nlinarith
      omega
  · have hg1 : g ≤ 1 := by omega
    have h2n : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk
    rcases eq_or_lt_of_le hg1 with rfl | hg0
    · simpa using h2n.trans hkn
    · obtain rfl : g = 0 := Nat.lt_one_iff.mp hg0
      have : n + 1 ≤ 2 * n := by omega
      simpa using this.trans (h2n.trans hkn)

/-- Lower bound for $R^g$-vertex-cuts of $\mathrm{HCN}_n$: for `1 ≤ n` and `g ≤ n - 1`, every
$R^g$-vertex-cut `F` of `hcnGraph n` has cardinality at least $2^g (n + 1 - g)$. -/
theorem two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph {n g : ℕ} (hn : 1 ≤ n) (hg : g ≤ n - 1)
    {F : Set ((Fin n → Bool) × (Fin n → Bool))} (hF : IsRgVertexCut (hcnGraph n) g F) :
    2 ^ g * (n + 1 - g) ≤ F.ncard := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl : g = 0 := by omega
    simpa using two_le_ncard_of_isRgVertexCut_hcnGraph_one hF
  · by_contra hlt
    classical
    have hF_lt_target : F.ncard < 2 ^ g * (n + 1 - g) := Nat.lt_of_not_ge hlt
    have hF_lt_pow : F.ncard < 2 ^ n := hF_lt_target.trans_le (two_pow_mul_le_two_pow hn hg)
    let U : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x ↦ {y : Fin n → Bool | (x, y) ∈ F}.ncard < n
    have hU_ne : U.Nonempty := by
      by_contra hU_empty
      have hall : ∀ x : Fin n → Bool, n ≤ {y : Fin n → Bool | (x, y) ∈ F}.ncard := fun x ↦ by
        by_contra hx
        exact hU_empty ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Nat.lt_of_not_ge hx⟩⟩
      have hsum_eq : F.ncard = ∑ x : Fin n → Bool, {y : Fin n → Bool | (x, y) ∈ F}.ncard := by
        simpa using ncard_fst_mem_finset_eq_sum F Finset.univ
      have hge : 2 ^ n * n ≤ F.ncard := by
        rw [hsum_eq]
        exact (by simp : 2 ^ n * n = ∑ _x : Fin n → Bool, n).trans_le
          (Finset.sum_le_sum fun x _ ↦ hall x)
      have h2n_pow : 2 ^ n ≤ 2 ^ n * n := Nat.le_mul_of_pos_right (2 ^ n) (by omega)
      omega
    obtain ⟨x₀, hx₀U⟩ := hU_ne
    have hx₀_lt : {y : Fin n → Bool | (x₀, y) ∈ F}.ncard < n := (Finset.mem_filter.mp hx₀U).2
    have hx₀_compl_ne : ({y : Fin n → Bool | (x₀, y) ∈ F}ᶜ).Nonempty := by
      refine Set.nonempty_compl.mpr fun hEq ↦ ?_
      rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card] at hx₀_lt
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hx₀_lt
      exact Nat.not_lt.mpr Nat.lt_two_pow_self.le hx₀_lt
    obtain ⟨y₀, hy₀⟩ := hx₀_compl_ne
    let u₀ : ↥Fᶜ := ⟨(x₀, y₀), hy₀⟩
    have hex_unreach : ∃ v₁ : ↥Fᶜ, ¬ ((hcnGraph n).induce Fᶜ).Reachable u₀ v₁ := by
      by_contra hall_reach; push Not at hall_reach
      exact hF.not_preconnected fun a b ↦ (hall_reach a).symm.trans (hall_reach b)
    obtain ⟨v₁, hv₁_unreach⟩ := hex_unreach
    let A : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      {v | ∃ hv : v ∈ Fᶜ, ((hcnGraph n).induce Fᶜ).Reachable v₁ ⟨v, hv⟩}
    have hv₁A : v₁.1 ∈ A := ⟨v₁.2, SimpleGraph.Reachable.refl v₁⟩
    have hA_closed : ∀ u ∈ A, ∀ w, (hcnGraph n).Adj u w → w ∈ Fᶜ → w ∈ A :=
      fun _ ⟨_, hru⟩ _ hadj hw ↦ ⟨hw, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
    have hext_sub_F : (hcnGraph n).externalNeighborSet A ⊆ F := fun w hw ↦ by
      obtain ⟨hwA, u, huA, hadj⟩ := ((hcnGraph n).mem_externalNeighborSet_iff).mp hw
      by_contra hwF; exact hwA (hA_closed u huA w hadj hwF)
    have hA_deg : ∀ u ∈ A, g ≤ ((hcnGraph n).neighborSet u ∩ A).ncard := fun u ⟨huF, hru⟩ ↦
      (isGoodNeighborFaultSet_iff.mp hF.isGoodNeighborFaultSet u huF).trans
        (Set.ncard_le_ncard fun w ⟨hadj, hwF⟩ ↦ ⟨hadj, hA_closed u ⟨huF, hru⟩ w hadj hwF⟩)
    have hA_high_fault : ∀ u ∈ A, n ≤ {y : Fin n → Bool | (u.1, y) ∈ F}.ncard :=
      fun u ⟨huF, hru⟩ ↦ by
        by_contra hlt_n
        exact hv₁_unreach ((reachable_all_low_fault_clusters hn2 hF_lt_pow hx₀_lt hy₀
          (Nat.lt_of_not_ge hlt_n) huF).trans hru.symm)
    let Aslice : (Fin n → Bool) → Set (Fin n → Bool) := fun x ↦ {y | (x, y) ∈ A}
    let I₁ : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ (Aslice x).Nonempty
    have hk_pos : 1 ≤ #I₁ := Finset.one_le_card.mpr
      ⟨v₁.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₁.1.2, hv₁A⟩⟩
    have hkn_le_F : #I₁ * n ≤ F.ncard := by
      calc
        #I₁ * n = ∑ _x ∈ I₁, n := by simp
        _ ≤ ∑ x ∈ I₁, {y : Fin n → Bool | (x, y) ∈ F}.ncard := Finset.sum_le_sum fun x hx ↦ by
          obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp hx; exact hA_high_fault (x, y) hy
        _ = {u ∈ F | u.1 ∈ I₁}.ncard := (ncard_fst_mem_finset_eq_sum F I₁).symm
        _ ≤ F.ncard := Set.ncard_le_ncard (fun _ h ↦ h.1)
    let outFromI₁ : (Fin n → Bool) → Set (Fin n → Bool) :=
      fun x ↦ {y ∈ Aslice x | (hcnOutsideNeighbor (x, y)).1 ∉ I₁}
    have hcube_ext_le : ∀ x ∈ I₁,
        ((SimpleGraph.hypercubeGraph n).externalNeighborSet (Aslice x)).ncard ≤
          {y : Fin n → Bool | (x, y) ∈ F}.ncard := fun x _ ↦
      Set.ncard_le_ncard fun y hy ↦ by
        obtain ⟨hyA, y', hy'A, hadj⟩ :=
          ((SimpleGraph.hypercubeGraph n).mem_externalNeighborSet_iff).mp hy
        exact hext_sub_F (((hcnGraph n).mem_externalNeighborSet_iff).mpr
          ⟨hyA, (x, y'), hy'A, Or.inl ⟨rfl, hadj⟩⟩)
    have hmaster_sum_le :
        ∑ x ∈ I₁, (((SimpleGraph.hypercubeGraph n).externalNeighborSet (Aslice x)).ncard +
          (outFromI₁ x).ncard) ≤ F.ncard := by
      let S_out : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
        I₁.biUnion fun x ↦ (outFromI₁ x).toFinset.image (fun y ↦ hcnOutsideNeighbor (x, y))
      have hSout_disj : (I₁ : Set (Fin n → Bool)).PairwiseDisjoint
          (fun x ↦ (outFromI₁ x).toFinset.image (fun y ↦ hcnOutsideNeighbor (x, y))) := by
        intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨_, -, hEq⟩ := Finset.mem_image.mp hw₂
        exact hne (Prod.mk.inj ((hcnOutsideNeighbor_involutive n).injective hEq)).1.symm
      have hSout_card : #S_out = ∑ x ∈ I₁, (outFromI₁ x).ncard := by
        rw [Finset.card_biUnion hSout_disj]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hinj : Injective (fun y : Fin n → Bool ↦ hcnOutsideNeighbor (x, y)) :=
          fun _ _ h ↦ (Prod.mk.inj ((hcnOutsideNeighbor_involutive n).injective h)).2
        rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset, Set.coe_toFinset]
      have hSout_sub : (S_out : Set _) ⊆ {w ∈ F | w.1 ∉ I₁} := by
        intro w hw
        simp only [S_out, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
          Set.mem_toFinset] at hw
        obtain ⟨x, _, y, ⟨hyA, hynotI⟩, rfl⟩ := hw
        have hw_notA : hcnOutsideNeighbor (x, y) ∉ A := fun hwA ↦ hynotI
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcnOutsideNeighbor (x, y)).2, hwA⟩)
        exact ⟨hext_sub_F (((hcnGraph n).mem_externalNeighborSet_iff).mpr
          ⟨hw_notA, (x, y), hyA, adj_hcnOutsideNeighbor hn (x, y)⟩), hynotI⟩
      have hout_le : ∑ x ∈ I₁, (outFromI₁ x).ncard ≤ {w ∈ F | w.1 ∉ I₁}.ncard := by
        rw [← hSout_card, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hSout_sub
      have hin_eq := ncard_fst_mem_finset_eq_sum F I₁
      have hdisj_in_out : Disjoint {w ∈ F | w.1 ∈ I₁} {w ∈ F | w.1 ∉ I₁} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have htot_le : {w ∈ F | w.1 ∈ I₁}.ncard + {w ∈ F | w.1 ∉ I₁}.ncard ≤ F.ncard := by
        rw [← Set.ncard_union_eq hdisj_in_out]
        exact Set.ncard_le_ncard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
      rw [Finset.sum_add_distrib]
      have hin_le := Finset.sum_le_sum hcube_ext_le
      omega
    have hcluster_deg : ∀ x y, (x, y) ∈ A →
        ((hcnGraph n).neighborSet (x, y) ∩ A).ncard ≤
          ((SimpleGraph.hypercubeGraph n).neighborSet y ∩ Aslice x).ncard +
            ({hcnOutsideNeighbor (x, y)} ∩ A).ncard := by
      intro x y _
      let Sin := (Prod.mk x) '' ((SimpleGraph.hypercubeGraph n).neighborSet y ∩ Aslice x)
      let Sout := {hcnOutsideNeighbor (x, y)} ∩ A
      have hsub : (hcnGraph n).neighborSet (x, y) ∩ A ⊆ Sin ∪ Sout := by
        rintro w ⟨hadj, hwA⟩
        rcases (hcnGraph_adj_iff_of_one_le hn).mp hadj with ⟨h1, h2⟩ | rfl
        · have hw_eq : (x, w.2) = w := Prod.ext h1 rfl
          exact Or.inl ⟨w.2, ⟨h2, hw_eq.symm ▸ hwA⟩, hw_eq⟩
        · exact Or.inr ⟨rfl, hwA⟩
      have hinj : Injective (Prod.mk x : (Fin n → Bool) → _) := fun _ _ h ↦ (Prod.mk.inj h).2
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le Sin Sout).trans_eq
        (by rw [Set.ncard_image_of_injective _ hinj]))
    rcases eq_or_lt_of_le hk_pos with hk1 | hk2
    · obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hk1.symm
      have hx₁_mem : x₁ ∈ I₁ := by rw [hx₁_eq]; exact Finset.mem_singleton_self x₁
      have hx₁_ne : (Aslice x₁).Nonempty := (Finset.mem_filter.mp hx₁_mem).2
      have hout_eq_all : outFromI₁ x₁ = Aslice x₁ := by
        ext y
        refine ⟨And.left, fun hy ↦ ⟨hy, ?_⟩⟩
        rw [hx₁_eq, Finset.mem_singleton]
        exact hcnOutsideNeighbor_fst_ne hn (x₁, y)
      have hdeg_x₁ : ∀ y ∈ Aslice x₁,
          g ≤ ((SimpleGraph.hypercubeGraph n).neighborSet y ∩ Aslice x₁).ncard := by
        intro y hy
        have hmain := hA_deg (x₁, y) hy
        have hle := hcluster_deg x₁ y hy
        have hout_empty : {hcnOutsideNeighbor (x₁, y)} ∩ A = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro rfl hwA
          have hwI : (hcnOutsideNeighbor (x₁, y)).1 ∈ I₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcnOutsideNeighbor (x₁, y)).2, hwA⟩
          rw [hx₁_eq, Finset.mem_singleton] at hwI
          exact hcnOutsideNeighbor_fst_ne hn (x₁, y) hwI
        have h0 : ({hcnOutsideNeighbor (x₁, y)} ∩ A).ncard = 0 := by
          rw [hout_empty, Set.ncard_empty]
        omega
      have hclosed_ge := two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph
        (by omega : g ≤ n) hx₁_ne hdeg_x₁
      rw [ncard_setClosedNeighborSet_eq_add_externalNeighborSet] at hclosed_ge
      rw [hx₁_eq, Finset.sum_singleton, hout_eq_all] at hmaster_sum_le
      omega
    · have hge_target : 2 ^ g * (n + 1 - g) ≤ F.ncard := by
        refine two_pow_mul_le_of_cluster_bounds hn2 hg hk2 hkn_le_F fun hg2 ↦ ?_
        have hterm : ∀ x ∈ I₁,
            2 ^ (g - 1) * (n + 2 - g) - #I₁ ≤
              ((SimpleGraph.hypercubeGraph n).externalNeighborSet (Aslice x)).ncard +
                (outFromI₁ x).ncard := by
          intro x hxI₁
          have hx_ne : (Aslice x).Nonempty := (Finset.mem_filter.mp hxI₁).2
          have hdeg_x : ∀ y ∈ Aslice x,
              g - 1 ≤ ((SimpleGraph.hypercubeGraph n).neighborSet y ∩ Aslice x).ncard := by
            intro y hy
            have hmain := hA_deg (x, y) hy
            have hle := hcluster_deg x y hy
            have hopp : ({hcnOutsideNeighbor (x, y)} ∩ A).ncard ≤ 1 :=
              (Set.ncard_inter_le_ncard_left _ _).trans (by simp)
            omega
          have hclosed_ge := two_pow_mul_le_ncard_setClosedNeighborSet_hypercubeGraph
            (by omega : g - 1 ≤ n) hx_ne hdeg_x
          have hsub_eq : n + 1 - (g - 1) = n + 2 - g := by omega
          rw [hsub_eq, ncard_setClosedNeighborSet_eq_add_externalNeighborSet] at hclosed_ge
          have hbad_sub : Aslice x ⊆ outFromI₁ x ∪ (I₁ : Set (Fin n → Bool)) := fun y hy ↦ by
            by_cases hmem : (hcnOutsideNeighbor (x, y)).1 ∈ I₁
            · right
              by_cases hxy : x = y
              · exact hxy ▸ hxI₁
              · simpa [hcnOutsideNeighbor_of_ne (u := (x, y)) hxy] using hmem
            · exact Or.inl ⟨hy, hmem⟩
          have hAslice_le : (Aslice x).ncard ≤ (outFromI₁ x).ncard + #I₁ :=
            (Set.ncard_le_ncard hbad_sub).trans
              ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_coe_finset]))
          omega
        calc
          #I₁ * (2 ^ (g - 1) * (n + 2 - g) - #I₁)
            = ∑ _x ∈ I₁, (2 ^ (g - 1) * (n + 2 - g) - #I₁) := by simp
          _ ≤ ∑ x ∈ I₁, (((SimpleGraph.hypercubeGraph n).externalNeighborSet (Aslice x)).ncard +
                (outFromI₁ x).ncard) := Finset.sum_le_sum hterm
          _ ≤ F.ncard := hmaster_sum_le
      omega

/-! ### Canonical $g$-subcube cut witness and exact $R^g$-vertex-connectivity -/

private def hcnSubcubeSet (n g : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {u | u.1 = (fun _ ↦ false) ∧ ∀ j : Fin n, g ≤ j.val → u.2 j = false}

private def toSubcubeVec {n g : ℕ} (w : Fin g → Bool) : Fin n → Bool :=
  fun j ↦ if h : j.val < g then w ⟨j.val, h⟩ else false

private lemma mem_hcnSubcubeSet_toSubcubeVec {n g : ℕ} (w : Fin g → Bool) :
    ((fun _ ↦ false), toSubcubeVec (n := n) w) ∈ hcnSubcubeSet n g := by
  refine ⟨rfl, fun j hj ↦ ?_⟩
  have hnot : ¬ j.val < g := by omega
  simp [toSubcubeVec, hnot]

private lemma toSubcubeVec_injective {n g : ℕ} (hg : g ≤ n) :
    Injective (toSubcubeVec (n := n) (g := g)) := fun w₁ w₂ hEq ↦
  funext fun i ↦ by
    have hval := congrFun hEq ⟨i.val, i.isLt.trans_le hg⟩
    simpa [toSubcubeVec, i.isLt] using hval

private lemma hcnSubcubeSet_eq_range {n g : ℕ} (hg : g ≤ n) :
    hcnSubcubeSet n g =
      Set.range (fun w : Fin g → Bool ↦ ((fun _ : Fin n ↦ false), toSubcubeVec (n := n) w)) := by
  ext ⟨x, y⟩
  simp only [hcnSubcubeSet, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨fun i ↦ y ⟨i.val, i.isLt.trans_le hg⟩, hx.symm, funext fun j ↦ ?_⟩,
    fun ⟨w, h1, h2⟩ ↦ h1 ▸ h2 ▸ mem_hcnSubcubeSet_toSubcubeVec w⟩
  by_cases hlt : j.val < g
  · simp [toSubcubeVec, hlt]
  · simp [toSubcubeVec, hlt, hy j (by omega)]

private lemma nonempty_hcnSubcubeSet (n g : ℕ) : (hcnSubcubeSet n g).Nonempty :=
  ⟨(fun _ ↦ false, fun _ ↦ false), rfl, fun _ _ ↦ rfl⟩

private lemma ncard_hcnSubcubeSet {n g : ℕ} (hg : g ≤ n) :
    (hcnSubcubeSet n g).ncard = 2 ^ g := by
  have hinj : Injective
      (fun w : Fin g → Bool ↦ ((fun _ : Fin n ↦ false), toSubcubeVec (n := n) w)) :=
    fun _ _ h ↦ toSubcubeVec_injective hg (Prod.mk.inj h).2
  rw [hcnSubcubeSet_eq_range hg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

private lemma ncard_externalNeighborSet_hcnSubcubeSet {n g : ℕ} (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    ((hcnGraph n).externalNeighborSet (hcnSubcubeSet n g)).ncard = 2 ^ g * (n + 1 - g) := by
  have hgn : g ≤ n := by omega
  let z₀ : Fin n → Bool := fun _ ↦ false
  let X₀ := hcnSubcubeSet n g
  let F₀ := (hcnGraph n).externalNeighborSet X₀
  let Fin_set : Set ((Fin n → Bool) × (Fin n → Bool)) := {v ∈ F₀ | v.1 = z₀}
  let Fout_set : Set ((Fin n → Bool) × (Fin n → Bool)) := {v ∈ F₀ | v.1 ≠ z₀}
  have hdisj : Disjoint Fin_set Fout_set := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : Fin_set ∪ Fout_set = F₀ := by
    ext v; by_cases hv : v.1 = z₀ <;> simp [Fin_set, Fout_set, hv]
  let inMap : (Fin g → Bool) × {i : Fin n // g ≤ i.val} →
      (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (z₀, Function.update (toSubcubeVec (n := n) p.1) p.2.1 true)
  have hinMap_range : Fin_set = Set.range inMap := by
    ext ⟨x, y⟩
    simp only [Fin_set, F₀, SimpleGraph.mem_externalNeighborSet_iff, Set.mem_ofPred_eq,
      Set.mem_range, inMap, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hnotX, u, huX, hadj⟩, rfl⟩
      have hcube : (SimpleGraph.hypercubeGraph n).Adj u.2 y :=
        (hcnGraph_adj_iff_of_fst_eq (v := (z₀, y)) huX.1).mp hadj
      obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hcube
      have hi_ge : g ≤ i.val := by
        by_contra hlt
        refine hnotX ⟨rfl, fun j hj ↦ ?_⟩
        have hji : j ≠ i := fun h ↦ by subst h; omega
        simp only [Function.update_of_ne hji]
        exact huX.2 j hj
      have hui_false : u.2 i = false := huX.2 i hi_ge
      have hu_mem : u ∈ hcnSubcubeSet n g := huX
      rw [hcnSubcubeSet_eq_range hgn] at hu_mem
      obtain ⟨w, hw⟩ := hu_mem
      have hw_eq : toSubcubeVec (n := n) w = u.2 := (Prod.mk.inj hw).2
      refine ⟨(w, ⟨i, hi_ge⟩), rfl, ?_⟩
      rw [hw_eq, hui_false]; rfl
    · rintro ⟨⟨w, ⟨i, hi⟩⟩, h1, h2⟩
      subst h1; subst h2
      have hwi_false : toSubcubeVec (n := n) w i = false :=
        (mem_hcnSubcubeSet_toSubcubeVec (n := n) w).2 i hi
      refine ⟨⟨fun hX ↦ by simpa using hX.2 i hi,
        (z₀, toSubcubeVec (n := n) w), mem_hcnSubcubeSet_toSubcubeVec w,
        Or.inl ⟨rfl, SimpleGraph.adj_hypercubeGraph_update _ i (by simp [hwi_false])⟩⟩, rfl⟩
  have hinMap_inj : Injective inMap := by
    rintro ⟨w₁, ⟨i₁, hi₁⟩⟩ ⟨w₂, ⟨i₂, hi₂⟩⟩ hEq
    have hy := (Prod.mk.inj hEq).2
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hval := congrFun hy i₁
      have hw₂_false : toSubcubeVec (n := n) w₂ i₁ = false :=
        (mem_hcnSubcubeSet_toSubcubeVec (n := n) w₂).2 i₁ hi₁
      simp [hne, hw₂_false] at hval
    subst hi_eq
    have hw_eq : w₁ = w₂ := funext fun r ↦ by
      let j : Fin n := ⟨r.val, r.isLt.trans_le hgn⟩
      have hji : j ≠ i₁ := fun h ↦ by have : r.val = i₁.val := congrArg Fin.val h; omega
      simpa [Function.update_of_ne hji, toSubcubeVec, j, r.isLt] using congrFun hy j
    subst hw_eq; rfl
  let idxEquiv : {i : Fin n // g ≤ i.val} ≃ Fin (n - g) :=
    { toFun := fun i ↦ ⟨i.1.val - g, by omega⟩
      invFun := fun k ↦ ⟨⟨g + k.val, by omega⟩, by dsimp only; omega⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp only; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  have hFin_card : Fin_set.ncard = 2 ^ g * (n - g) := by
    rw [hinMap_range, Set.ncard_range_of_injective hinMap_inj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_congr idxEquiv]
    simp
  have hFout_eq : Fout_set = hcnOutsideNeighbor '' X₀ := by
    ext v
    simp only [Fout_set, F₀, SimpleGraph.mem_externalNeighborSet_iff, Set.mem_ofPred_eq,
      Set.mem_image]
    refine ⟨fun ⟨⟨_, u, huX, hadj⟩, hvne⟩ ↦ ?_, fun ⟨u, huX, hEq⟩ ↦ ?_⟩
    · have huv1 : u.1 ≠ v.1 := fun h ↦ hvne (h.symm.trans huX.1)
      exact ⟨u, huX, (eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj huv1).symm⟩
    · subst hEq
      have hfst : (hcnOutsideNeighbor u).1 ≠ z₀ :=
        fun hEq ↦ hcnOutsideNeighbor_fst_ne hn u (hEq.trans huX.1.symm)
      exact ⟨⟨fun hX ↦ hfst hX.1, u, huX, adj_hcnOutsideNeighbor hn u⟩, hfst⟩
  have hFout_card : Fout_set.ncard = 2 ^ g := by
    rw [hFout_eq, Set.ncard_image_of_injective _ (hcnOutsideNeighbor_involutive n).injective,
      ncard_hcnSubcubeSet hgn]
  have hsub_eq : n + 1 - g = (n - g) + 1 := by omega
  change F₀.ncard = 2 ^ g * (n + 1 - g)
  rw [← hunion, Set.ncard_union_eq hdisj, hFin_card, hFout_card, hsub_eq, Nat.mul_add, Nat.mul_one]

private lemma isGoodNeighborFaultSet_externalNeighborSet_hcnSubcubeSet {n g : ℕ}
    (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    IsGoodNeighborFaultSet (hcnGraph n) g
      ((hcnGraph n).externalNeighborSet (hcnSubcubeSet n g)) := by
  rw [isGoodNeighborFaultSet_iff]
  let z₀ : Fin n → Bool := fun _ ↦ false
  let X₀ := hcnSubcubeSet n g
  let F₀ := (hcnGraph n).externalNeighborSet X₀
  intro v hvF₀
  rcases eq_or_ne g 0 with rfl | hg0
  · exact Nat.zero_le _
  · let nbr : Fin g → (Fin n → Bool) × (Fin n → Bool) :=
      fun k ↦ (z₀, Function.update v.2 ⟨k.val, by omega⟩ (!v.2 ⟨k.val, by omega⟩))
    have hnbr_inj : Injective nbr := by
      intro k₁ k₂ hEq
      by_contra hne
      have hk_ne : (⟨k₁.val, by omega⟩ : Fin n) ≠ ⟨k₂.val, by omega⟩ :=
        fun h ↦ hne (Fin.ext (Fin.mk.inj h))
      have hval := congrFun (Prod.mk.inj hEq).2 ⟨k₁.val, by omega⟩
      simp only [Function.update_self, Function.update_of_ne hk_ne] at hval
      exact Bool.not_ne_self _ hval
    by_cases hvX₀ : v ∈ X₀
    · have hnbr_mem : ∀ k : Fin g, nbr k ∈ (hcnGraph n).neighborSet v \ F₀ := fun k ↦ by
        have hkX₀ : nbr k ∈ X₀ := ⟨rfl, fun j hj ↦ by
          have hjk : j ≠ ⟨k.val, by omega⟩ := fun h ↦ by
            have : j.val = k.val := congrArg Fin.val h; omega
          dsimp only [nbr]; rw [Function.update_of_ne hjk]; exact hvX₀.2 j hj⟩
        exact ⟨Or.inl ⟨hvX₀.1, SimpleGraph.adj_hypercubeGraph_update _ _ (Bool.not_ne_self _)⟩,
          Set.disjoint_left.mp ((hcnGraph n).disjoint_externalNeighborSet X₀) hkX₀⟩
      have hle := Set.ncard_le_ncard (s := Set.range nbr) (by rintro _ ⟨k, rfl⟩; exact hnbr_mem k)
      rwa [Set.ncard_range_of_injective hnbr_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
        at hle
    · by_cases hv1 : v.1 = z₀
      · classical
        let T : Finset (Fin n) := Finset.univ.filter fun j ↦ g ≤ j.val ∧ v.2 j = true
        have hT_gt1 : 1 < #T := by
          by_contra hle1
          have hle1' : #T ≤ 1 := by omega
          rcases eq_or_lt_of_le hle1' with h1 | h0
          · obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp h1
            have hj₁_mem : j₁ ∈ T := hj₁_eq ▸ Finset.mem_singleton_self j₁
            have hj₁_prop := (Finset.mem_filter.mp hj₁_mem).2
            let u : (Fin n → Bool) × (Fin n → Bool) := (z₀, Function.update v.2 j₁ false)
            have huX₀ : u ∈ X₀ := ⟨rfl, fun j hj ↦ by
              by_cases hjj₁ : j = j₁
              · subst hjj₁; simp [u]
              · dsimp only [u]; rw [Function.update_of_ne hjj₁]
                cases hvj : v.2 j
                · rfl
                · exfalso
                  have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hvj⟩
                  rw [hj₁_eq, Finset.mem_singleton] at hj_mem
                  exact hjj₁ hj_mem⟩
            have hadj : (hcnGraph n).Adj u v := by
              refine Or.inl ⟨hv1.symm, ?_⟩
              have hv_upd : v.2 = Function.update u.2 j₁ true := funext fun k ↦ by
                by_cases hkj₁ : k = j₁
                · subst hkj₁; simpa [u] using hj₁_prop.2
                · simp [u, Function.update_of_ne hkj₁]
              rw [hv_upd]
              exact SimpleGraph.adj_hypercubeGraph_update u.2 j₁ (by simp [u])
            exact hvF₀ (((hcnGraph n).mem_externalNeighborSet_iff).mpr ⟨hvX₀, u, huX₀, hadj⟩)
          · have hemp : T = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
            refine hvX₀ ⟨hv1, fun j hj ↦ ?_⟩
            cases hvj : v.2 j
            · rfl
            · exfalso
              have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hvj⟩
              simp [hemp] at hjT
        obtain ⟨j₁, j₂, hj₁T, hj₂T, hj₁₂⟩ := Finset.one_lt_card_iff.mp hT_gt1
        have hj₁P := (Finset.mem_filter.mp hj₁T).2
        have hj₂P := (Finset.mem_filter.mp hj₂T).2
        have hnbr_mem : ∀ k : Fin g, nbr k ∈ (hcnGraph n).neighborSet v \ F₀ := fun k ↦ by
          have hj₁_ne : j₁ ≠ ⟨k.val, by omega⟩ := fun h ↦ by
            have : j₁.val = k.val := congrArg Fin.val h; omega
          have hj₂_ne : j₂ ≠ ⟨k.val, by omega⟩ := fun h ↦ by
            have : j₂.val = k.val := congrArg Fin.val h; omega
          have htrue₁ : (nbr k).2 j₁ = true := by
            dsimp only [nbr]; rw [Function.update_of_ne hj₁_ne]; exact hj₁P.2
          have htrue₂ : (nbr k).2 j₂ = true := by
            dsimp only [nbr]; rw [Function.update_of_ne hj₂_ne]; exact hj₂P.2
          refine ⟨Or.inl ⟨hv1, SimpleGraph.adj_hypercubeGraph_update _ _ (Bool.not_ne_self _)⟩,
            fun hkF₀ ↦ ?_⟩
          obtain ⟨_, u, huX₀, hadj⟩ := ((hcnGraph n).mem_externalNeighborSet_iff).mp hkF₀
          obtain ⟨i, _, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp
            ((hcnGraph_adj_iff_of_fst_eq huX₀.1).mp hadj)
          by_cases hij₁ : j₁ = i
          · subst hij₁
            have h2 := heq j₂ hj₁₂.symm
            rw [htrue₂, huX₀.2 j₂ hj₂P.1] at h2
            exact Bool.false_ne_true h2
          · have h1 := heq j₁ hij₁
            rw [htrue₁, huX₀.2 j₁ hj₁P.1] at h1
            exact Bool.false_ne_true h1
        have hle := Set.ncard_le_ncard (s := Set.range nbr)
          (by rintro _ ⟨k, rfl⟩; exact hnbr_mem k)
        rwa [Set.ncard_range_of_injective hnbr_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
          at hle
      · have hsub_F₀ : {y' : Fin n → Bool | (v.1, y') ∈ F₀}.Subsingleton := by
          intro y₁ hy₁ y₂ hy₂
          obtain ⟨_, u₁, hu₁X, hadj₁⟩ := ((hcnGraph n).mem_externalNeighborSet_iff).mp hy₁
          obtain ⟨_, u₂, hu₂X, hadj₂⟩ := ((hcnGraph n).mem_externalNeighborSet_iff).mp hy₂
          have h1 := eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj₁
            (fun h ↦ hv1 (h.symm.trans hu₁X.1))
          have h2 := eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj₂
            (fun h ↦ hv1 (h.symm.trans hu₂X.1))
          have ho₁ : hcnOutsideNeighbor (v.1, y₁) ∈ X₀ := by
            rw [h1, hcnOutsideNeighbor_hcnOutsideNeighbor]; exact hu₁X
          have ho₂ : hcnOutsideNeighbor (v.1, y₂) ∈ X₀ := by
            rw [h2, hcnOutsideNeighbor_hcnOutsideNeighbor]; exact hu₂X
          let ones : Fin n → Bool := fun _ ↦ true
          by_cases hx_ones : v.1 = ones
          · have hy_eq : ∀ y' : Fin n → Bool, hcnOutsideNeighbor (v.1, y') ∈ X₀ → y' = ones := by
              intro y' ho
              by_contra hne_ones
              have hxy' : v.1 ≠ y' := fun h ↦ hne_ones (h.symm.trans hx_ones)
              rw [hcnOutsideNeighbor_of_ne (u := (v.1, y')) hxy'] at ho
              have hj := ho.2 ⟨g, by omega⟩ (Nat.le_refl g)
              rw [hx_ones] at hj; simp at hj
            exact (hy_eq y₁ ho₁).trans (hy_eq y₂ ho₂).symm
          · have hy_eq : ∀ y' : Fin n → Bool, hcnOutsideNeighbor (v.1, y') ∈ X₀ → y' = z₀ := by
              intro y' ho
              by_cases hxy' : v.1 = y'
              · exfalso
                rw [hcnOutsideNeighbor_of_eq (u := (v.1, y')) hxy'] at ho
                apply hx_ones
                ext i
                simpa [bitCompl_apply, z₀, ones] using congrFun ho.1 i
              · rw [hcnOutsideNeighbor_of_ne (u := (v.1, y')) hxy'] at ho; exact ho.1
            exact (hy_eq y₁ ho₁).trans (hy_eq y₂ ho₂).symm
        let N_cube := (SimpleGraph.hypercubeGraph n).neighborSet v.2
        let bad := {y' : Fin n → Bool | (v.1, y') ∈ F₀}
        have hbad_le : bad.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hsub_F₀
        have hN_card : N_cube.ncard = n := by
          rw [SimpleGraph.ncard_neighborSet, SimpleGraph.degree_hypercubeGraph]
        have hsdiff_ge : n - 1 ≤ (N_cube \ bad).ncard := by
          have hle_sum := (Set.ncard_le_ncard (Set.subset_sdiff_union N_cube bad)).trans
            (Set.ncard_union_le _ _)
          omega
        have hinj : Injective (Prod.mk v.1 : (Fin n → Bool) → _) := fun _ _ h ↦ (Prod.mk.inj h).2
        have himg_sub : (Prod.mk v.1) '' (N_cube \ bad) ⊆ (hcnGraph n).neighborSet v \ F₀ := by
          rintro _ ⟨y', ⟨hadj, hnotF⟩, rfl⟩; exact ⟨Or.inl ⟨rfl, hadj⟩, hnotF⟩
        have hle_nbr := Set.ncard_le_ncard himg_sub
        rw [Set.ncard_image_of_injective _ hinj] at hle_nbr
        change g ≤ ((hcnGraph n).neighborSet v \ F₀).ncard
        omega

private lemma isRgVertexCut_externalNeighborSet_hcnSubcubeSet {n g : ℕ}
    (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    IsRgVertexCut (hcnGraph n) g ((hcnGraph n).externalNeighborSet (hcnSubcubeSet n g)) := by
  let X₀ := hcnSubcubeSet n g
  let F₀ := (hcnGraph n).externalNeighborSet X₀
  let B := ((hcnGraph n).setClosedNeighborSet X₀)ᶜ
  have hB_ne : B.Nonempty := by
    let b₀ : (Fin n → Bool) × (Fin n → Bool) := (fun _ ↦ true, fun _ ↦ false)
    refine ⟨b₀, fun hb ↦ ?_⟩
    rcases (SimpleGraph.mem_setClosedNeighborSet _ _ _).mp hb with hbX | ⟨u, huX, hadj⟩
    · have h0 := congrFun hbX.1 ⟨0, hn⟩; simp at h0
    · have hfst : u.1 ≠ b₀.1 := fun hEq ↦ by
        have h0 := congrFun (huX.1.symm.trans hEq) ⟨0, hn⟩; simp at h0
      have hb_eq := eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj hfst
      have hu_eq : u = hcnOutsideNeighbor b₀ := by rw [hb_eq, hcnOutsideNeighbor_hcnOutsideNeighbor]
      have hb_ne : b₀.1 ≠ b₀.2 := fun hEq ↦ by have h0 := congrFun hEq ⟨0, hn⟩; simp at h0
      rw [hcnOutsideNeighbor_of_ne hb_ne] at hu_eq
      have hj := huX.2 ⟨g, by omega⟩ (Nat.le_refl g)
      rw [hu_eq] at hj; simp at hj
  have hdisj : Disjoint X₀ B := Set.disjoint_left.mpr fun _ huX huB ↦
    huB ((SimpleGraph.mem_setClosedNeighborSet _ _ _).mpr (Or.inl huX))
  have hunion : X₀ ∪ B = F₀ᶜ := by
    have hclosed := setClosedNeighborSet_eq_union_externalNeighborSet (hcnGraph n) X₀
    have hd := Set.disjoint_left.mp ((hcnGraph n).disjoint_externalNeighborSet X₀)
    ext v
    change v ∈ X₀ ∪ ((hcnGraph n).setClosedNeighborSet X₀)ᶜ ↔ v ∈ F₀ᶜ
    rw [hclosed]
    change v ∈ X₀ ∨ ¬ (v ∈ X₀ ∨ v ∈ F₀) ↔ v ∉ F₀
    by_cases hvX : v ∈ X₀
    · exact ⟨fun _ ↦ hd hvX, fun _ ↦ Or.inl hvX⟩
    · tauto
  have hno : ∀ a ∈ X₀, ∀ b ∈ B, ¬ (hcnGraph n).Adj a b := fun a ha _ hb hadj ↦
    hb ((SimpleGraph.mem_setClosedNeighborSet _ _ _).mpr (Or.inr ⟨a, ha, hadj⟩))
  exact isRgVertexCut_of_partition (nonempty_hcnSubcubeSet n g) hB_ne hdisj hunion hno
    (isGoodNeighborFaultSet_externalNeighborSet_hcnSubcubeSet hn hg)

/-- For `1 ≤ n` and `g ≤ n - 1`, there exists a vertex subset `X` of cardinality $2^g$ in
`hcnGraph n` whose external neighborhood `(hcnGraph n).externalNeighborSet X` is an
$R^g$-vertex-cut of cardinality $2^g (n + 1 - g)$. -/
theorem exists_externalNeighborSet_isRgVertexCut_hcnGraph {n g : ℕ} (hn : 1 ≤ n)
    (hg : g ≤ n - 1) :
    ∃ X : Set ((Fin n → Bool) × (Fin n → Bool)),
      X.ncard = 2 ^ g ∧
        IsRgVertexCut (hcnGraph n) g ((hcnGraph n).externalNeighborSet X) ∧
        ((hcnGraph n).externalNeighborSet X).ncard = 2 ^ g * (n + 1 - g) :=
  ⟨hcnSubcubeSet n g,
    ncard_hcnSubcubeSet (by omega),
    isRgVertexCut_externalNeighborSet_hcnSubcubeSet hn hg,
    ncard_externalNeighborSet_hcnSubcubeSet hn hg⟩

/-- For `1 ≤ n` and `g ≤ n - 1`, $2^g (n + 1 - g)$ is the least cardinality of a finite
$R^g$-vertex-cut of `hcnGraph n`. -/
theorem isLeast_ncard_isRgVertexCut_hcnGraph {n g : ℕ} (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    IsLeast
      {k : ℕ | ∃ F : Set ((Fin n → Bool) × (Fin n → Bool)),
        F.Finite ∧ IsRgVertexCut (hcnGraph n) g F ∧ F.ncard = k}
      (2 ^ g * (n + 1 - g)) := by
  refine ⟨⟨(hcnGraph n).externalNeighborSet (hcnSubcubeSet n g), Set.toFinite _,
    isRgVertexCut_externalNeighborSet_hcnSubcubeSet hn hg,
    ncard_externalNeighborSet_hcnSubcubeSet hn hg⟩, ?_⟩
  rintro _ ⟨F, -, hF, rfl⟩
  exact two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph hn hg hF

/-- Exact $R^g$-vertex-connectivity of the $n$-dimensional hierarchical cubic network:
for `1 ≤ n` and `g ≤ n - 1`, $\kappa^g(\mathrm{HCN}_n) = 2^g (n + 1 - g)$. -/
theorem rgVertexConnectivity_hcnGraph {n g : ℕ} (hn : 1 ≤ n) (hg : g ≤ n - 1) :
    rgVertexConnectivity (hcnGraph n) g = 2 ^ g * (n + 1 - g) :=
  rgVertexConnectivity_eq_of_isLeast (isLeast_ncard_isRgVertexCut_hcnGraph hn hg)

/-- Concrete evaluation witness for `rgVertexConnectivity_hcnGraph` across dimensions `n = 1, 2, 3`:
$\kappa^0(\mathrm{HCN}_1) = 2$, $\kappa^1(\mathrm{HCN}_2) = 4$, and
$\kappa^2(\mathrm{HCN}_3) = 8$. -/
theorem rgVertexConnectivity_hcnGraph_witness :
    rgVertexConnectivity (hcnGraph 1) 0 = 2 ∧
      rgVertexConnectivity (hcnGraph 2) 1 = 4 ∧
      rgVertexConnectivity (hcnGraph 3) 2 = 8 :=
  ⟨by simpa using rgVertexConnectivity_hcnGraph (n := 1) (g := 0) (by decide) (by decide),
   by simpa using rgVertexConnectivity_hcnGraph (n := 2) (g := 1) (by decide) (by decide),
   by simpa using rgVertexConnectivity_hcnGraph (n := 3) (g := 2) (by decide) (by decide)⟩

end Papers.arxiv_1812_00004
