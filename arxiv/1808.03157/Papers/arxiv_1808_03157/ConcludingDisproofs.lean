module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v3 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1808_03157.BoundsAndRemarks

import Mathlib.Data.Nat.Bitwise

/-!
# Multicolour and Hypergraph Book Ramsey Lower Bounds and Disproofs

This module formalizes the multicolour and $s$-uniform hypergraph lower bounds, reductions, and
asymptotic disproofs from the concluding remarks of David Conlon's paper *"The Ramsey number of
books"* (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3), proved unconditionally under
standard Lean axioms.

Product colourings and probabilistic union bounds yield $r(k; q) - 1 \ge 2^{qk/4}$ and hence
$r(B_n^{(k)}; q + 1) \ge 2^{qk/4} n$ for $q \ge 2$ and $k \ge 3$, refuting $(q + 1)^k n + o(n)$ for
$q \ge 29$ and reducing any $3^k n + o(n)$ bound on $r(B_n^{(k)}; 3)$ to $r(k) \le 3^k + 1$.
Uniformity projection and the Erdős–Hajnal stepping-up construction from $3$-uniform to $4$-uniform
hypergraphs combine with Conlon's blow-up bound $r(B_n^{(k, s)}) \ge (r(K_{k/s}^{(s)}) - 1) n$ to
refute $r(B_n^{(k, s)}) = 2^{\binom{k}{s-1}} n + o(n)$ for every uniformity $s \ge 4$.

## Main declarations

- `Papers.arxiv_1808_03157.mul_pred_multicolorCliqueRamsey_le_add`,
  `Papers.arxiv_1808_03157.two_rpow_mul_div_four_le_pred_multicolorCliqueRamsey`,
  `Papers.arxiv_1808_03157.two_pow_mul_div_four_le_pred_multicolorCliqueRamsey`,
  `Papers.arxiv_1808_03157.two_rpow_mul_div_four_mul_le_multicolorBookRamsey`,
  `Papers.arxiv_1808_03157.two_pow_mul_div_four_mul_le_multicolorBookRamsey`: supermultiplicativity
  and
  exponential lower bounds $2^{qk/4} \le r(k; q) - 1$ and $2^{qk/4} n \le r(B_n^{(k)}; q + 1)$.
- `Papers.arxiv_1808_03157.not_multicolorBookRamsey_sub_pow_mul_isLittleO`,
  `cliqueRamsey_le_three_pow_add_one_of_multicolorBookRamsey_three_isLittleO`:
  refutation of $(q + 1)^k n + o(n)$ for $q \ge 29$, $k \ge 3$, and $3$-colour clique reduction.
- `Papers.arxiv_1808_03157.hypergraphRamsey₂_le_succ_uniformity`,
  `Papers.arxiv_1808_03157.two_pow_div_two_le_pred_hypergraphRamsey₂_three_succ`,
  `Papers.arxiv_1808_03157.two_pow_pred_hypergraphRamsey₂_three_le_four`,
  `Papers.arxiv_1808_03157.exists_dvd_two_mul_two_pow_choose_le_uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.not_forall_uniformBookRamsey₂_sub_two_pow_choose_isLittleO`: uniformity
  monotonicity,
  Erdős–Hajnal stepping-up, and disproof of $2^{\binom{k}{s-1}} n + o(n)$ for $s \ge 4$.

## Source correspondence

Source file: `Books.tex`:
- Section 4 (lines 298–299): `Papers.arxiv_1808_03157.mul_pred_multicolorCliqueRamsey_le_add`,
  `Papers.arxiv_1808_03157.two_rpow_mul_div_four_le_pred_multicolorCliqueRamsey`,
  `Papers.arxiv_1808_03157.two_pow_mul_div_four_le_pred_multicolorCliqueRamsey`,
  `Papers.arxiv_1808_03157.two_rpow_mul_div_four_mul_le_multicolorBookRamsey`,
  `Papers.arxiv_1808_03157.two_pow_mul_div_four_mul_le_multicolorBookRamsey`,
  `Papers.arxiv_1808_03157.not_multicolorBookRamsey_sub_pow_mul_isLittleO`,
  `cliqueRamsey_le_three_pow_add_one_of_multicolorBookRamsey_three_isLittleO`.
- Section 4 (lines 300–305): `Papers.arxiv_1808_03157.hypergraphRamsey₂_le_succ_uniformity`,
  `Papers.arxiv_1808_03157.two_pow_div_two_le_pred_hypergraphRamsey₂_three_succ`,
  `Papers.arxiv_1808_03157.two_pow_pred_hypergraphRamsey₂_three_le_four`,
  `Papers.arxiv_1808_03157.exists_dvd_two_mul_two_pow_choose_le_uniformBookRamsey₂`,
  `Papers.arxiv_1808_03157.not_forall_uniformBookRamsey₂_sub_two_pow_choose_isLittleO`.

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph
open scoped Nat

private lemma not_isLittleO_atTop_of_linear_lower {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ f n) :
    ¬ (f =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) := by
  intro ho
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ho.bound (half_pos hc))
  let n : ℕ := max 1 N₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_max_left 1 N₀)
  have hlow : c * (n : ℝ) ≤ f n := hle n (le_max_left 1 N₀)
  have hf_nonneg : 0 ≤ f n := (by positivity : 0 ≤ c * (n : ℝ)).trans hlow
  have hup := hN₀ n (le_max_right 1 N₀)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg, abs_of_nonneg hn_pos.le] at hup
  linarith [mul_lt_mul_of_pos_right (half_lt_self hc) hn_pos]

/-! ### 1. Multicolour Clique Product Bound, `2^{qk/4} n` Book Bound, and Large-`q` Refutation -/

section MulticolourDisproof

/-- Product-colouring supermultiplicativity of `SimpleGraph.multicolorCliqueRamsey`: for all
`a, b, k : ℕ`, `(r(k; a) - 1) * (r(k; b) - 1) ≤ r(k; a + b) - 1`. -/
theorem mul_pred_multicolorCliqueRamsey_le_add (a b k : ℕ) :
    (multicolorCliqueRamsey (fun _ : Fin a ↦ k) - 1) *
        (multicolorCliqueRamsey (fun _ : Fin b ↦ k) - 1) ≤
      multicolorCliqueRamsey (fun _ : Fin (a + b) ↦ k) - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | _ha
  · have h0 : multicolorCliqueRamsey (fun _ : Fin (0 + b) ↦ k) =
        multicolorCliqueRamsey (fun _ : Fin b ↦ k) :=
      multicolorCliqueRamsey_comp_equiv (finCongr (Nat.zero_add b)) (fun _ : Fin b ↦ k)
    rw [multicolorCliqueRamsey_isEmpty (k := fun _ : Fin 0 ↦ k), h0]; simp
  rcases Nat.eq_zero_or_pos b with rfl | _hb
  · have h0 : multicolorCliqueRamsey (fun _ : Fin (a + 0) ↦ k) =
        multicolorCliqueRamsey (fun _ : Fin a ↦ k) :=
      multicolorCliqueRamsey_comp_equiv (finCongr (Nat.add_zero a)) (fun _ : Fin a ↦ k)
    rw [multicolorCliqueRamsey_isEmpty (k := fun _ : Fin 0 ↦ k), h0]; simp
  set A := multicolorCliqueRamsey (fun _ : Fin a ↦ k) - 1
  set B := multicolorCliqueRamsey (fun _ : Fin b ↦ k) - 1
  rcases Nat.eq_zero_or_pos A with hA | hA
  · simp [hA]
  rcases Nat.eq_zero_or_pos B with hB | hB
  · simp [hB]
  suffices hlt : A * B < multicolorCliqueRamsey (fun _ : Fin (a + b) ↦ k) by omega
  rw [lt_multicolorCliqueRamsey_iff]
  have hnotA := lt_multicolorCliqueRamsey_iff.mp
    (show A < multicolorCliqueRamsey (fun _ : Fin a ↦ k) by omega)
  have hnotB := lt_multicolorCliqueRamsey_iff.mp
    (show B < multicolorCliqueRamsey (fun _ : Fin b ↦ k) by omega)
  rw [isEdgeRamsey_iff] at hnotA hnotB; push Not at hnotA hnotB
  obtain ⟨χ₁, hχ₁⟩ := hnotA; obtain ⟨χ₂, hχ₂⟩ := hnotB
  intro hR_fin
  have hR := (Iso.completeGraph finProdFinEquiv).isEdgeRamsey_iff.mpr hR_fin
  let C : TopEdgeLabeling (Fin A × Fin B) (Fin (a + b)) :=
    EdgeLabeling.mk
      (fun u v huv ↦ if h1 : u.1 = v.1 then
        Fin.natAdd a (χ₂ ⟨s(u.2, v.2), fun h2 ↦ huv (Prod.ext h1 h2)⟩)
      else Fin.castAdd b (χ₁ ⟨s(u.1, v.1), h1⟩))
      (fun u v _ ↦ by
        split_ifs with h1 h2 h2
        · exact congrArg (Fin.natAdd a) (congrArg χ₂ (Subtype.ext Sym2.eq_swap))
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · exact congrArg (Fin.castAdd b) (congrArg χ₁ (Subtype.ext Sym2.eq_swap)))
  obtain ⟨c, ⟨g⟩⟩ := isEdgeRamsey_iff.mp hR C
  refine Fin.addCases (fun c₁ hg ↦ ?_) (fun c₂ hg ↦ ?_) c g
  · have hdiff : ∀ {x y : Fin k}, x ≠ y →
        ∃ hne : (hg x).1 ≠ (hg y).1, χ₁ ⟨s((hg x).1, (hg y).1), hne⟩ = c₁ := by
      intro x y hxy
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (hg x) (hg y)).mp (hg.toHom.map_adj hxy)
      rw [EdgeLabeling.get_mk] at hget; split_ifs at hget with hsame
      · have hval := congrArg Fin.val hget; simp at hval; omega
      · exact ⟨hsame, Fin.castAdd_injective a b hget⟩
    exact (hχ₁ c₁).false ⟨⟨fun x : Fin k ↦ (hg x).1, fun hxy ↦
      (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨(hdiff hxy).1, (hdiff hxy).2⟩⟩,
      fun _ _ hfst ↦ by_contra fun hxy ↦ (hdiff hxy).1 hfst⟩
  · have hsame_fst : ∀ {x y : Fin k}, x ≠ y → (hg x).1 = (hg y).1 := by
      intro x y hxy
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (hg x) (hg y)).mp (hg.toHom.map_adj hxy)
      rw [EdgeLabeling.get_mk] at hget; split_ifs at hget with hsame
      · exact hsame
      · have hval := congrArg Fin.val hget; simp at hval; omega
    refine (hχ₂ c₂).false ⟨⟨fun x : Fin k ↦ (hg x).2, fun {x y} hxy ↦ ?_⟩,
      fun x y hsnd ↦ by_contra fun hxy ↦ hxy (hg.injective (Prod.ext (hsame_fst hxy) hsnd))⟩
    obtain ⟨hguv, hget⟩ := (TopEdgeLabeling.labelGraph_adj (hg x) (hg y)).mp (hg.toHom.map_adj hxy)
    rw [EdgeLabeling.get_mk] at hget; split_ifs at hget with hsame
    · exact (TopEdgeLabeling.labelGraph_adj _ _).mpr
        ⟨fun h ↦ hguv (Prod.ext hsame h), Fin.natAdd_injective b a hget⟩
    · exact False.elim (hsame (hsame_fst hxy))

private lemma card_mono_clique_labelings {N q : ℕ} (S : Finset (Fin N)) (c : Fin q) :
    #(univ.filter fun C : TopEdgeLabeling (Fin N) (Fin q) ↦
        (C.labelGraph c).IsClique (S : Set (Fin N))) * q ^ (S.card.choose 2) =
      q ^ (N.choose 2) := by
  classical
  let P : (⊤ : SimpleGraph (Fin N)).edgeSet → Prop := fun e ↦ ∀ x ∈ e.1, x ∈ S
  have hP_iff (C : TopEdgeLabeling (Fin N) (Fin q)) :
      (C.labelGraph c).IsClique (S : Set (Fin N)) ↔ ∀ e, P e → C e = c :=
    ⟨fun hcl ⟨e, he⟩ hPe ↦ by
      induction e using Sym2.inductionOn with | hf x y =>
      exact ((TopEdgeLabeling.labelGraph_adj x y).mp
        (hcl (hPe x (Sym2.mem_mk_left x y)) (hPe y (Sym2.mem_mk_right x y)) he)).2,
     fun hC x hx y hy hxy ↦
      (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, hC ⟨s(x, y), hxy⟩ fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩⟩
  have hcard_P : Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} = S.card.choose 2 := by
    rw [← Fintype.card_coe S, ← card_edgeFinset_top_eq_card_choose_two, edgeFinset_card]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨e, he⟩, hPe⟩ ↦ ⟨Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : S)) e hPe, by
          induction e using Sym2.inductionOn with | hf x y => exact Subtype.coe_ne_coe.mp he⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e.map Subtype.val, by
            induction e using Sym2.inductionOn with | hf x y => exact Subtype.coe_injective.ne he⟩,
          by induction e using Sym2.inductionOn with | hf x y =>
             intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [x.2, y.2]⟩
        left_inv := fun ⟨⟨e, _⟩, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl
        right_inv := fun ⟨e, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl }
  have hcard_compl : Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} +
      Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} = N.choose 2 := by
    rw [Fintype.card_subtype_compl]
    have hle := Fintype.card_subtype_le P
    have htot : Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet = N.choose 2 := by
      rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    omega
  have hcard_filter : #(univ.filter fun C : TopEdgeLabeling (Fin N) (Fin q) ↦
      (C.labelGraph c).IsClique (S : Set (Fin N))) =
      q ^ Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} := by
    rw [← Fintype.card_coe]
    let build (g : {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} → Fin q) :
        TopEdgeLabeling (Fin N) (Fin q) := fun e ↦ if h : P e then c else g ⟨e, h⟩
    refine (Fintype.card_congr
      { toFun := fun C e ↦ C.1 e.1
        invFun := fun g ↦ ⟨build g, mem_filter.mpr ⟨mem_univ _, (hP_iff (build g)).mpr fun e hPe ↦
          dite_eq_left_iff.mpr fun h ↦ (h hPe).elim⟩⟩
        left_inv := fun ⟨C, hC⟩ ↦ Subtype.ext (funext fun e ↦ by
          change (if h : P e then c else C e) = C e
          by_cases hPe : P e
          · exact (dite_eq_left_iff.mpr fun h ↦ (h hPe).elim).trans
              (((hP_iff C).mp (mem_filter.mp hC).2) e hPe).symm
          · exact dite_eq_right_iff.mpr fun h ↦ (hPe h).elim)
        right_inv := fun g ↦ funext fun ⟨e, hneP⟩ ↦ by
          change (if h : P e then c else g ⟨e, h⟩) = g ⟨e, hneP⟩; split_ifs; rfl }).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hcard_filter, ← pow_add, ← hcard_P, add_comm, hcard_compl]

private lemma lt_multicolorCliqueRamsey_of_choose_mul_lt {N q k : ℕ} (hq : 1 ≤ q)
    (h : N.choose k * q < q ^ (k.choose 2)) :
    N < multicolorCliqueRamsey (fun _ : Fin q ↦ k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | _hk
  · have hch0 : (0 : ℕ).choose 2 = 0 := rfl
    rw [Nat.choose_zero_right, one_mul, hch0, pow_zero] at h; omega
  rw [lt_multicolorCliqueRamsey_iff]; intro hR
  by_cases hNk : N < k
  · obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR (fun _ ↦ ⟨0, hq⟩)
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega
  push Not at hNk
  let 𝒜 : Finset (Finset (Fin N)) := univ.powersetCard k
  let bad (p : Fin q × Finset (Fin N)) : Finset (TopEdgeLabeling (Fin N) (Fin q)) :=
    univ.filter fun C ↦ (C.labelGraph p.1).IsClique (p.2 : Set (Fin N))
  have hcov : (univ : Finset (TopEdgeLabeling (Fin N) (Fin q))) ⊆
      ((univ : Finset (Fin q)) ×ˢ 𝒜).biUnion bad := fun C _ ↦ by
    obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hR C
    have hncf := (not_cliqueFree_iff_top_isContained k).mpr hc
    rw [CliqueFree] at hncf; push Not at hncf; obtain ⟨S, hS⟩ := hncf
    exact mem_biUnion.mpr ⟨(c, S),
      mem_product.mpr ⟨mem_univ c, mem_powersetCard.mpr ⟨subset_univ _, hS.card_eq⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hS.isClique⟩⟩
  have hub : q ^ (N.choose 2) * q ^ (k.choose 2) ≤ (N.choose k * q) * q ^ (N.choose 2) :=
    calc q ^ (N.choose 2) * q ^ (k.choose 2)
        = #(univ : Finset (TopEdgeLabeling (Fin N) (Fin q))) * q ^ (k.choose 2) := by
            rw [card_univ, card_topEdgeLabeling, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (∑ p ∈ (univ : Finset (Fin q)) ×ˢ 𝒜, #(bad p)) * q ^ (k.choose 2) :=
          Nat.mul_le_mul_right _ ((card_le_card hcov).trans card_biUnion_le)
      _ = ∑ p ∈ (univ : Finset (Fin q)) ×ˢ 𝒜, #(bad p) * q ^ (k.choose 2) := sum_mul _ _ _
      _ = ∑ _p ∈ (univ : Finset (Fin q)) ×ˢ 𝒜, q ^ (N.choose 2) :=
          sum_congr rfl fun p hp ↦ by
            have hScard : p.2.card = k := (mem_powersetCard.mp (mem_product.mp hp).2).2
            simpa [bad, hScard] using card_mono_clique_labelings p.2 p.1
      _ = (N.choose k * q) * q ^ (N.choose 2) := by
          rw [sum_const, smul_eq_mul, card_product, card_univ, Fintype.card_fin,
            card_powersetCard, card_univ, Fintype.card_fin]; ring
  have hlt_mul := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hq : 0 < q ^ (N.choose 2))
  rw [mul_comm (q ^ (N.choose 2))] at hub
  exact (lt_of_le_of_lt hub hlt_mul).false

private lemma eighty_one_mul_sixteen_pow_lt_factorial_pow_four {k : ℕ} (hk : 5 ≤ k) :
    81 * 16 ^ k < (k !) ^ 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => norm_num [Nat.factorial]
  | succ d ih =>
    have h16 : 16 ≤ (5 + d + 1) ^ 4 :=
      (by norm_num : 16 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
    calc 81 * 16 ^ (5 + (d + 1)) = 16 * (81 * 16 ^ (5 + d)) := by
          rw [show 5 + (d + 1) = (5 + d) + 1 by omega, pow_succ]; ring
      _ < 16 * ((5 + d)!) ^ 4 := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
      _ ≤ (5 + d + 1) ^ 4 * ((5 + d)!) ^ 4 := Nat.mul_le_mul_right _ h16
      _ = ((5 + (d + 1))!) ^ 4 := by
          rw [← mul_pow, show 5 + (d + 1) = (5 + d) + 1 by omega, Nat.factorial_succ]

private lemma two_rpow_le_pred_multicolorCliqueRamsey_base {q k : ℕ} (hq : q = 2 ∨ q = 3)
    (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) ≤
      ((multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · rcases hq with rfl | rfl
    · rw [multicolorCliqueRamsey_fin_two, cliqueRamsey_three_three]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (2 : ℝ) * (3 : ℕ) / 4 ≤ 2)).trans (by norm_num)
    · have hmul := mul_pred_multicolorCliqueRamsey_le_add 2 1 3
      rw [multicolorCliqueRamsey_fin_two, cliqueRamsey_three_three, multicolorCliqueRamsey_unique]
        at hmul
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (3 : ℝ) * (3 : ℕ) / 4 ≤ 3)).trans
        ((by norm_num : (2 : ℝ) ^ (3 : ℝ) ≤ 10).trans
          (Nat.ofNat_le_cast.mpr
            (show 10 ≤ multicolorCliqueRamsey (fun _ : Fin 3 ↦ 3) - 1 by omega)))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with rfl | hk5'
  · rcases hq with rfl | rfl
    · have hlt4 : 4 < multicolorCliqueRamsey (fun _ : Fin 2 ↦ 4) :=
        lt_multicolorCliqueRamsey_of_choose_mul_lt (by decide) (by decide)
      calc (2 : ℝ) ^ ((2 : ℝ) * (4 : ℕ) / 4)
          = ((4 : ℕ) : ℝ) := by rw [show (2 : ℝ) * (4 : ℕ) / 4 = (2 : ℝ) by norm_num]; norm_num
        _ ≤ ((multicolorCliqueRamsey (fun _ : Fin 2 ↦ 4) - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (show 4 ≤ multicolorCliqueRamsey (fun _ : Fin 2 ↦ 4) - 1 by omega)
    · have hlt8 : 8 < multicolorCliqueRamsey (fun _ : Fin 3 ↦ 4) :=
        lt_multicolorCliqueRamsey_of_choose_mul_lt (by decide) (by decide)
      calc (2 : ℝ) ^ ((3 : ℝ) * (4 : ℕ) / 4)
          = ((8 : ℕ) : ℝ) := by rw [show (3 : ℝ) * (4 : ℕ) / 4 = (3 : ℝ) by norm_num]; norm_num
        _ ≤ ((multicolorCliqueRamsey (fun _ : Fin 3 ↦ 4) - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (show 8 ≤ multicolorCliqueRamsey (fun _ : Fin 3 ↦ 4) - 1 by omega)
  have hk5 : 5 ≤ k := Nat.succ_le_of_lt hk5'
  let x : ℝ := (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4)
  let N : ℕ := ⌈x⌉₊
  have hx4 : x ^ 4 = (((2 ^ q) ^ k : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast x 4]; dsimp only [x]
    rw [← Real.rpow_mul zero_le_two,
      show (q : ℝ) * (k : ℝ) / 4 * (4 : ℕ) = ((q * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    push_cast; rw [pow_mul]
  have hN4_nat : N ^ 4 ≤ (if q = 2 then 3 else 2) * (2 ^ q) ^ k := by
    refine Nat.cast_le (α := ℝ).mp ?_
    have hkR : (5 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk5
    rcases hq with rfl | rfl
    · have hx4' : 4 ≤ x := (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      have hN_le : (N : ℝ) ≤ (5 / 4) * x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
      calc ((N ^ 4 : ℕ) : ℝ) ≤ ((5 / 4) * x) ^ 4 :=
            (by push_cast; rfl : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ) ^ 4).trans_le
              (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 4)
        _ ≤ 3 * x ^ 4 := (mul_pow _ _ 4).trans_le
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        _ = (((if 2 = 2 then 3 else 2) * (2 ^ 2) ^ k : ℕ) : ℝ) := by rw [hx4]; norm_num
    · have hx8' : 8 ≤ x := (by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      have hN_le : (N : ℝ) ≤ (9 / 8) * x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
      calc ((N ^ 4 : ℕ) : ℝ) ≤ ((9 / 8) * x) ^ 4 :=
            (by push_cast; rfl : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ) ^ 4).trans_le
              (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 4)
        _ ≤ 2 * x ^ 4 := (mul_pow _ _ 4).trans_le
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        _ = (((if 3 = 2 then 3 else 2) * (2 ^ 3) ^ k : ℕ) : ℝ) := by rw [hx4]; norm_num
  have hN_lt_ramsey : N < multicolorCliqueRamsey (fun _ : Fin q ↦ k) := by
    apply lt_multicolorCliqueRamsey_of_choose_mul_lt (by omega)
    suffices hmul : (N.choose k * q) * k ! < q ^ (k.choose 2) * k ! from
      lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
    suffices hpow4 : ((N.choose k * q) * k !) ^ 4 < (q ^ (k.choose 2) * k !) ^ 4 by
      by_contra! hge; exact (not_le_of_gt hpow4) (Nat.pow_le_pow_left hge 4)
    have hchoose_fac : (N.choose k * q) * k ! ≤ q * N ^ k := by
      rw [show (N.choose k * q) * k ! = q * (k ! * N.choose k) by ring,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left q (Nat.descFactorial_le_pow N k)
    have h2ch : 2 * k.choose 2 = k * (k - 1) := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [Nat.choose_two_right, show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      · rw [Nat.choose_two_right, Nat.add_sub_cancel,
          show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hk_split : k * k = k + k * (k - 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk5; rw [show 5 + d - 1 = 4 + d by omega]; ring
    calc ((N.choose k * q) * k !) ^ 4 ≤ (q * N ^ k) ^ 4 := Nat.pow_le_pow_left hchoose_fac 4
      _ = q ^ 4 * (N ^ 4) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 4]
      _ ≤ q ^ 4 * ((if q = 2 then 3 else 2) * (2 ^ q) ^ k) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN4_nat k)
      _ = q ^ 4 * ((if q = 2 then 3 else 2) * 2 ^ q) ^ k * (2 ^ q) ^ (k * (k - 1)) := by
          rw [mul_pow, ← pow_mul, hk_split, pow_add, ← mul_assoc, ← mul_assoc,
            mul_assoc (q ^ 4), ← mul_pow]
      _ ≤ 81 * 16 ^ k * (q ^ 2) ^ (k * (k - 1)) := by
          rcases hq with rfl | rfl
          · exact Nat.mul_le_mul (Nat.mul_le_mul (by decide)
              (Nat.pow_le_pow_left (by decide) k)) le_rfl
          · exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _)
      _ < (k !) ^ 4 * (q ^ 2) ^ (k * (k - 1)) :=
          Nat.mul_lt_mul_of_pos_right (eighty_one_mul_sixteen_pow_lt_factorial_pow_four hk5)
            (Nat.pow_pos (show 0 < q ^ 2 by rcases hq with rfl | rfl <;> decide))
      _ = (q ^ (k.choose 2) * k !) ^ 4 := by
          rw [← pow_mul, ← h2ch, ← mul_assoc, show 2 * 2 = 4 from rfl,
            mul_comm 4 (k.choose 2), pow_mul, mul_comm ((k !) ^ 4), ← mul_pow]
  exact (Nat.le_ceil x).trans
    (Nat.cast_le.mpr (show N ≤ multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1 by omega))

/-- **Real exponential lower bound for diagonal multicolour clique Ramsey numbers**: for `2 ≤ q` and
`3 ≤ k`, `(2 : ℝ) ^ (q * k / 4) ≤ r(k; q) - 1`. -/
theorem two_rpow_mul_div_four_le_pred_multicolorCliqueRamsey {q k : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) ≤
      ((multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1 : ℕ) : ℝ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases (by omega : q = 2 ∨ q = 3 ∨ 4 ≤ q) with rfl | rfl | hq4
    · exact two_rpow_le_pred_multicolorCliqueRamsey_base (Or.inl rfl) hk
    · exact two_rpow_le_pred_multicolorCliqueRamsey_base (Or.inr rfl) hk
    · let q' := q - 2
      have hprod := mul_pred_multicolorCliqueRamsey_le_add q' 2 k
      rw [show q = q' + 2 by omega]
      calc (2 : ℝ) ^ (((q' + 2 : ℕ) : ℝ) * (k : ℝ) / 4)
          = (2 : ℝ) ^ ((q' : ℝ) * (k : ℝ) / 4) * (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 4) := by
              rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
        _ ≤ ((multicolorCliqueRamsey (fun _ : Fin q' ↦ k) - 1 : ℕ) : ℝ) *
              ((multicolorCliqueRamsey (fun _ : Fin 2 ↦ k) - 1 : ℕ) : ℝ) :=
            mul_le_mul (ih q' (by omega) (by omega))
              (two_rpow_le_pred_multicolorCliqueRamsey_base (Or.inl rfl) hk)
              (by positivity) (Nat.cast_nonneg _)
        _ ≤ ((multicolorCliqueRamsey (fun _ : Fin (q' + 2) ↦ k) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hprod

/-- **Natural-number exponential lower bound for diagonal multicolour clique Ramsey numbers**: for
`2 ≤ q` and `3 ≤ k`, `2 ^ (q * k / 4) ≤ multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1`. -/
theorem two_pow_mul_div_four_le_pred_multicolorCliqueRamsey {q k : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k) :
    2 ^ (q * k / 4) ≤ multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1 := by
  refine Nat.cast_le (α := ℝ).mp ?_
  have hcast : (4 : ℝ) * ((q * k / 4 : ℕ) : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
    exact_mod_cast Nat.mul_div_le (q * k) 4
  calc ((2 ^ (q * k / 4) : ℕ) : ℝ)
      = (2 : ℝ) ^ ((q * k / 4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ ((multicolorCliqueRamsey (fun _ : Fin q ↦ k) - 1 : ℕ) : ℝ) :=
        two_rpow_mul_div_four_le_pred_multicolorCliqueRamsey hq hk

/-- **Real exponential lower bound for $(q + 1)$-colour book Ramsey numbers**: for `2 ≤ q`,
`3 ≤ k`, and `n : ℕ`, `(2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) * n ≤ multicolorBookRamsey (q + 1) k n`. -/
theorem two_rpow_mul_div_four_mul_le_multicolorBookRamsey {q k : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k)
    (n : ℕ) :
    (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) * (n : ℝ) ≤ (multicolorBookRamsey (q + 1) k n : ℝ) :=
  (mul_le_mul_of_nonneg_right (two_rpow_mul_div_four_le_pred_multicolorCliqueRamsey hq hk)
    (Nat.cast_nonneg n)).trans
    (by exact_mod_cast mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey q k n)

/-- **Natural-number exponential lower bound for $(q + 1)$-colour book Ramsey numbers**: for
`2 ≤ q`, `3 ≤ k`, and `n : ℕ`, `2 ^ (q * k / 4) * n ≤ multicolorBookRamsey (q + 1) k n`. -/
theorem two_pow_mul_div_four_mul_le_multicolorBookRamsey {q k : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k)
    (n : ℕ) :
    2 ^ (q * k / 4) * n ≤ multicolorBookRamsey (q + 1) k n :=
  (Nat.mul_le_mul_right n (two_pow_mul_div_four_le_pred_multicolorCliqueRamsey hq hk)).trans
    (mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey q k n)

/-- **Refutation of $(q + 1)^k n + o(n)$ for $(q + 1)$-colour book Ramsey numbers when $q \ge 29$**:
for all `29 ≤ q` and `3 ≤ k`, `multicolorBookRamsey (q + 1) k n - (q + 1)^k n` is not $o(n)$ as
$n \to \infty$. -/
theorem not_multicolorBookRamsey_sub_pow_mul_isLittleO {q k : ℕ} (hq : 29 ≤ q) (hk : 3 ≤ k) :
    ¬ ((fun n : ℕ ↦ (multicolorBookRamsey (q + 1) k n : ℝ) - ((q + 1 : ℝ) ^ k) * (n : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  let m : ℕ := q / 4
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 7 ≤ m by omega)
  have hnat_lt : q + 1 < 2 ^ m := by
    rw [hd, pow_add]
    have hmul : 128 * (d + 1) ≤ 2 ^ 7 * 2 ^ d := Nat.mul_le_mul_left 128 Nat.lt_two_pow_self
    omega
  have hm_le : (m : ℝ) ≤ (q : ℝ) / 4 := by
    have hcast : (4 : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.mul_div_le q 4
    linarith
  have hbase_lt : (q + 1 : ℝ) < (2 : ℝ) ^ ((q : ℝ) / 4) :=
    calc (q + 1 : ℝ) = ((q + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ < ((2 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_lt
      _ = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ ((q : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le one_le_two hm_le
  have hpow_lt : (q + 1 : ℝ) ^ k < (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) :=
    calc (q + 1 : ℝ) ^ k < ((2 : ℝ) ^ ((q : ℝ) / 4)) ^ k :=
          pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
      _ = (2 : ℝ) ^ ((q : ℝ) * (k : ℝ) / 4) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((q : ℝ) / 4)) k, ← Real.rpow_mul zero_le_two]
          ring_nf
  refine not_isLittleO_atTop_of_linear_lower (sub_pos.mpr hpow_lt) fun n _ ↦ ?_
  linarith [two_rpow_mul_div_four_mul_le_multicolorBookRamsey (by omega : 2 ≤ q) hk n]

/-- **$3$-colour book reduction to diagonal clique Ramsey numbers**: for any `k : ℕ`, if
`multicolorBookRamsey 3 k n = 3^k n + o(n)` as $n \to \infty$, then `cliqueRamsey k k ≤ 3 ^ k + 1`.
-/
theorem cliqueRamsey_le_three_pow_add_one_of_multicolorBookRamsey_three_isLittleO {k : ℕ}
    (h : (fun n : ℕ ↦ (multicolorBookRamsey 3 k n : ℝ) - (3 : ℝ) ^ k * (n : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    cliqueRamsey k k ≤ 3 ^ k + 1 := by
  by_contra! hgt
  refine not_isLittleO_atTop_of_linear_lower (c := 1) one_pos (fun n _ ↦ ?_) h
  have hbook : (cliqueRamsey k k - 1) * n ≤ multicolorBookRamsey 3 k n := by
    simpa [multicolorCliqueRamsey_fin_two] using
      mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey 2 k n
  have hreal : (((3 ^ k + 1) * n : ℕ) : ℝ) ≤ (multicolorBookRamsey 3 k n : ℝ) :=
    Nat.cast_le.mpr ((Nat.mul_le_mul_right n (by omega : 3 ^ k + 1 ≤ cliqueRamsey k k - 1)).trans
      hbook)
  push_cast at hreal; linarith

end MulticolourDisproof

/-! ### 2. Erdős–Hajnal Stepping-Up and Disproof of the `s`-Uniform Book Conjecture (`s ≥ 4`) -/

section HypergraphSteppingUp

/-- **Uniformity monotonicity of two-colour diagonal hypergraph Ramsey numbers**: for all
`r, m : ℕ`, `hypergraphRamsey₂ r m m ≤ hypergraphRamsey₂ (r + 1) (m + 1) (m + 1)`. -/
theorem hypergraphRamsey₂_le_succ_uniformity (r m : ℕ) :
    hypergraphRamsey₂ r m m ≤ hypergraphRamsey₂ (r + 1) (m + 1) (m + 1) := by
  set N := hypergraphRamsey₂ (r + 1) (m + 1) (m + 1)
  rw [hypergraphRamsey₂_le_iff, isHypergraphRamsey₂_iff]; intro c
  let c' : {e : Finset (Fin N) // e.card = r + 1} → Fin 2 := fun e ↦
    let he_ne : e.1.Nonempty := card_pos.mp (by omega)
    c ⟨e.1.erase (e.1.max' he_ne), by rw [card_erase_of_mem (max'_mem e.1 he_ne), e.2]; rfl⟩
  have hproj {col : Fin 2} {S : Finset (Fin N)} (hScard : S.card = m + 1)
      (hSmono : IsUniformMono (r + 1) c' col S) :
      ∃ S' : Finset (Fin N), S'.card = m ∧ IsUniformMono r c col S' := by
    have hSne : S.Nonempty := card_pos.mp (by omega)
    let u := S.max' hSne
    refine ⟨S.erase u, by rw [card_erase_of_mem (max'_mem S hSne), hScard]; rfl,
      isUniformMono_iff.mpr fun f hf hfS' ↦ ?_⟩
    have hu_not_f : u ∉ f := fun huf ↦ notMem_erase u S (hfS' huf)
    let g : Finset (Fin N) := insert u f
    have hg_card : g.card = r + 1 := by rw [card_insert_of_notMem hu_not_f, hf]
    have hg_sub : g ⊆ S :=
      insert_subset_iff.mpr ⟨max'_mem S hSne, hfS'.trans (erase_subset u S)⟩
    have hg_ne : g.Nonempty := insert_nonempty u f
    have hg_max : g.max' hg_ne = u := le_antisymm
      (max'_le g hg_ne u fun y hy ↦ (mem_insert.mp hy).elim le_of_eq fun hyf ↦
        le_max' S y (mem_of_mem_erase (hfS' hyf)))
      (le_max' g u (mem_insert_self u f))
    have hg_erase : g.erase (g.max' hg_ne) = f := by rw [hg_max, erase_insert hu_not_f]
    exact (congrArg c (Subtype.ext hg_erase.symm)).trans
      (isUniformMono_iff.mp hSmono g hg_card hg_sub)
  rcases isHypergraphRamsey₂_iff.mp (isHypergraphRamsey₂_hypergraphRamsey₂ (r + 1) (m + 1) (m + 1))
      c' with ⟨S, hSc, hSm⟩ | ⟨T, hTc, hTm⟩
  exacts [Or.inl (hproj hSc hSm), Or.inr (hproj hTc hTm)]

/-- **Exponential lower bound for $3$-uniform diagonal hypergraph Ramsey numbers**: for `3 ≤ m`,
`2 ^ (m / 2) ≤ hypergraphRamsey₂ 3 (m + 1) (m + 1) - 1`. -/
theorem two_pow_div_two_le_pred_hypergraphRamsey₂_three_succ {m : ℕ} (hm : 3 ≤ m) :
    2 ^ (m / 2) ≤ hypergraphRamsey₂ 3 (m + 1) (m + 1) - 1 := by
  have hlt : 2 ^ (m / 2) < hypergraphRamsey₂ 3 (m + 1) (m + 1) :=
    calc 2 ^ (m / 2)
        < SimpleGraph.cliqueRamsey m m := SimpleGraph.two_pow_div_two_lt_cliqueRamsey hm
      _ = hypergraphRamsey₂ 2 m m := by
          rw [SimpleGraph.cliqueRamsey_def, hypergraphRamsey₂_two_eq_edgeRamseyNumber₂]
      _ ≤ hypergraphRamsey₂ 3 (m + 1) (m + 1) := hypergraphRamsey₂_le_succ_uniformity 2 m
  omega

private def diffBits {N : ℕ} (x y : Fin (2 ^ N)) : Finset (Fin N) :=
  univ.filter fun i : Fin N ↦ x.1.testBit i.1 ≠ y.1.testBit i.1

private lemma diffBits_nonempty {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x ≠ y) :
    (diffBits x y).Nonempty := by
  by_contra! hempty
  refine hxy (Fin.ext (Nat.eq_of_testBit_eq fun i ↦ ?_))
  by_cases hi : i < N
  · have hnot : (⟨i, hi⟩ : Fin N) ∉ diffBits x y := hempty ▸ notMem_empty _
    simpa [diffBits] using hnot
  · have hpow : 2 ^ N ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (x.2.trans_le hpow),
      Nat.testBit_eq_false_of_lt (y.2.trans_le hpow)]

private def msd {N : ℕ} (x y : Fin (2 ^ N)) (hxy : x < y) : Fin N :=
  (diffBits x y).max' (diffBits_nonempty hxy.ne)

private lemma msd_congr {N : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 ^ N)} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) : msd x₁ y₁ h₁ = msd x₂ y₂ h₂ := by subst hx; subst hy; rfl

private lemma msd_eq_iff {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) (k : Fin N) :
    msd x y hxy = k ↔ x.1.testBit k.1 = false ∧ y.1.testBit k.1 = true ∧
      ∀ j : Fin N, k < j → x.1.testBit j.1 = y.1.testBit j.1 := by
  refine ⟨?_, fun ⟨hx, hy, hhigh⟩ ↦ le_antisymm
    (max'_le (diffBits x y) (diffBits_nonempty hxy.ne) k fun j hj ↦
      by_contra fun hkj ↦ (mem_filter.mp hj).2 (hhigh j (lt_of_not_ge hkj)))
    (le_max' (diffBits x y) k (mem_filter.mpr ⟨mem_univ k, by rw [hx, hy]; decide⟩))⟩
  rintro rfl; set d := msd x y hxy
  have hne_bit : x.1.testBit d.1 ≠ y.1.testBit d.1 :=
    (mem_filter.mp (max'_mem (diffBits x y) (diffBits_nonempty hxy.ne))).2
  have hhigh (j : Fin N) (hdj : d < j) : x.1.testBit j.1 = y.1.testBit j.1 :=
    by_contra fun hne_j ↦ not_le_of_gt hdj
      (le_max' (diffBits x y) j (mem_filter.mpr ⟨mem_univ j, hne_j⟩))
  cases hx : x.1.testBit d.1 <;> cases hy : y.1.testBit d.1
  · exact False.elim (hne_bit (hx.trans hy.symm))
  · exact ⟨rfl, rfl, hhigh⟩
  · refine False.elim (lt_asymm hxy (Nat.lt_of_testBit d.1 hy hx fun j hdj ↦ ?_))
    by_cases hjN : j < N
    · exact (hhigh ⟨j, hjN⟩ hdj).symm
    · have hpow : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (y.2.trans_le hpow),
        Nat.testBit_eq_false_of_lt (x.2.trans_le hpow)]
  · exact False.elim (hne_bit (hx.trans hy.symm))

private lemma msd_ne_adjacent {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    msd x y hxy ≠ msd y z hyz := fun heq ↦
  Bool.false_ne_true (((msd_eq_iff hyz _).mp heq.symm).1.symm.trans ((msd_eq_iff hxy _).mp rfl).2.1)

private lemma msd_trans_eq_max {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    msd x z (hxy.trans hyz) = max (msd x y hxy) (msd y z hyz) := by
  obtain ⟨hx1, hy1, hhigh1⟩ := (msd_eq_iff hxy (msd x y hxy)).mp rfl
  obtain ⟨hy2, hz2, hhigh2⟩ := (msd_eq_iff hyz (msd y z hyz)).mp rfl
  rcases lt_or_gt_of_ne (msd_ne_adjacent hxy hyz) with hlt | hgt
  · rw [max_eq_right hlt.le, msd_eq_iff]
    exact ⟨(hhigh1 _ hlt).trans hy2, hz2, fun j hj ↦ (hhigh1 j (hlt.trans hj)).trans (hhigh2 j hj)⟩
  · rw [max_eq_left hgt.le, msd_eq_iff]
    exact ⟨hx1, (hhigh2 _ hgt).symm.trans hy1,
      fun j hj ↦ (hhigh1 j hj).trans (hhigh2 j (hgt.trans hj))⟩

private lemma card_triple_of_lt {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset α).card = 3 := by
  have hac : a < c := hab.trans hbc
  rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]),
    card_insert_of_notMem (by simp [hbc.ne]), card_singleton]

private lemma card_triple_of_gt {α : Type*} [LinearOrder α] {a b c : α}
    (hcb : c < b) (hba : b < a) : ({a, b, c} : Finset α).card = 3 := by
  have hca : c < a := hcb.trans hba
  rw [card_insert_of_notMem (by simp [hba.ne.symm, hca.ne.symm]),
    card_insert_of_notMem (by simp [hcb.ne.symm]), card_singleton]

private def stepTripleColor {N : ℕ}
    (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2) (d₀ d₁ d₂ : Fin N) : Fin 2 :=
  if h₁ : d₀ < d₁ ∧ d₁ < d₂ then χ ⟨{d₀, d₁, d₂}, card_triple_of_lt h₁.1 h₁.2⟩
  else if h₂ : d₂ < d₁ ∧ d₁ < d₀ then χ ⟨{d₀, d₁, d₂}, card_triple_of_gt h₂.1 h₂.2⟩
  else if d₀ < d₁ then 0 else 1

private lemma stepTripleColor_of_lt {N : ℕ} (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    {d₀ d₁ d₂ : Fin N} (h01 : d₀ < d₁) (h12 : d₁ < d₂) :
    stepTripleColor χ d₀ d₁ d₂ = χ ⟨{d₀, d₁, d₂}, card_triple_of_lt h01 h12⟩ := by
  dsimp only [stepTripleColor]; exact dite_eq_left_of_eq_true (eq_true ⟨h01, h12⟩)

private lemma stepTripleColor_of_gt {N : ℕ} (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    {d₀ d₁ d₂ : Fin N} (h21 : d₂ < d₁) (h10 : d₁ < d₀) :
    stepTripleColor χ d₀ d₁ d₂ = χ ⟨{d₀, d₁, d₂}, card_triple_of_gt h21 h10⟩ := by
  dsimp only [stepTripleColor]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ lt_asymm h.1 h10),
    dite_eq_left_of_eq_true (eq_true ⟨h21, h10⟩)]

private lemma stepTripleColor_of_local_max {N : ℕ} (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    {d₀ d₁ d₂ : Fin N} (h01 : d₀ < d₁) (h21 : d₂ < d₁) : stepTripleColor χ d₀ d₁ d₂ = 0 := by
  dsimp only [stepTripleColor]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ lt_asymm h.2 h21),
    dite_eq_right_of_eq_false (eq_false fun h ↦ lt_asymm h.2 h01),
    ite_eq_left_iff.mpr fun h ↦ (h h01).elim]

private lemma stepTripleColor_of_local_min {N : ℕ} (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    {d₀ d₁ d₂ : Fin N} (h10 : d₁ < d₀) (h12 : d₁ < d₂) : stepTripleColor χ d₀ d₁ d₂ = 1 := by
  dsimp only [stepTripleColor]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ lt_asymm h.1 h10),
    dite_eq_right_of_eq_false (eq_false fun h ↦ lt_asymm h.1 h12),
    ite_eq_right_iff.mpr fun h ↦ (lt_asymm h h10).elim]

private def steppingUpColoring {N : ℕ} (χ : {e : Finset (Fin N) // e.card = 3} → Fin 2) :
    {e : Finset (Fin (2 ^ N)) // e.card = 4} → Fin 2 := fun e ↦
  let f := e.1.orderEmbOfFin e.2
  stepTripleColor χ (msd (f 0) (f 1) (f.strictMono (by decide)))
    (msd (f 1) (f 2) (f.strictMono (by decide))) (msd (f 2) (f 3) (f.strictMono (by decide)))

private lemma strictMono_fin_four {α : Type*} [Preorder α] {v : Fin 4 → α}
    (h01 : v 0 < v 1) (h12 : v 1 < v 2) (h23 : v 2 < v 3) : StrictMono v := by
  intro a b hab; fin_cases a <;> fin_cases b
  all_goals
    first
    | exact absurd hab (by decide) | exact h01 | exact h12 | exact h23
    | exact h01.trans h12 | exact h12.trans h23 | exact (h01.trans h12).trans h23

private lemma eval_steppingUpColoring_of_strictMono {N : ℕ}
    {χ : {e : Finset (Fin N) // e.card = 3} → Fin 2} {col : Fin 2} {S : Finset (Fin (2 ^ N))}
    (hSmono : IsUniformMono 4 (steppingUpColoring χ) col S) {v : Fin 4 → Fin (2 ^ N)}
    (hv : StrictMono v) (hvS : ∀ i : Fin 4, v i ∈ S) :
    stepTripleColor χ (msd (v 0) (v 1) (hv (show (0 : Fin 4) < 1 by decide)))
      (msd (v 1) (v 2) (hv (show (1 : Fin 4) < 2 by decide)))
      (msd (v 2) (v 3) (hv (show (2 : Fin 4) < 3 by decide))) = col := by
  let e : Finset (Fin (2 ^ N)) := univ.image v
  have he : e.card = 4 := by rw [card_image_of_injective _ hv.injective, card_fin]
  have hfun : ⇑(e.orderEmbOfFin he) = v :=
    (orderEmbOfFin_unique he (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  have hcol := isUniformMono_iff.mp hSmono e he (image_subset_iff.mpr fun i _ ↦ hvS i)
  dsimp only [steppingUpColoring] at hcol
  rwa [msd_congr (congrFun hfun 0) (congrFun hfun 1) _ _,
    msd_congr (congrFun hfun 1) (congrFun hfun 2) _ _,
    msd_congr (congrFun hfun 2) (congrFun hfun 3) _ _] at hcol

private lemma msd_eq_of_forall_le {N m : ℕ} (g : Fin (m + 1) ↪o Fin (2 ^ N))
    {a b : Fin (m + 1)} (hab : a < b) {k : Fin m} (hak : a ≤ k.castSucc) (hkb : k.succ ≤ b)
    (hle : ∀ j : Fin m, a ≤ j.castSucc → j.succ ≤ b →
      msd (g j.castSucc) (g j.succ) (g.strictMono j.castSucc_lt_succ) ≤
        msd (g k.castSucc) (g k.succ) (g.strictMono k.castSucc_lt_succ)) :
    msd (g a) (g b) (g.strictMono hab) =
      msd (g k.castSucc) (g k.succ) (g.strictMono k.castSucc_lt_succ) := by
  apply le_antisymm
  · suffices haux : ∀ (d : ℕ) (b : Fin (m + 1)) (hd : a.1 + 1 + d = b.1) (hab : a < b),
        (∀ j : Fin m, a ≤ j.castSucc → j.succ ≤ b →
          msd (g j.castSucc) (g j.succ) (g.strictMono j.castSucc_lt_succ) ≤
            msd (g k.castSucc) (g k.succ) (g.strictMono k.castSucc_lt_succ)) →
        msd (g a) (g b) (g.strictMono hab) ≤
          msd (g k.castSucc) (g k.succ) (g.strictMono k.castSucc_lt_succ) by
      have hab_nat : a.1 + 1 ≤ b.1 := hab
      exact haux (b.1 - (a.1 + 1)) b (by omega) hab hle
    intro d; induction d with
    | zero =>
      intro b hd hab hle'; let j₀ : Fin m := ⟨a.1, by omega⟩
      have ha : a = j₀.castSucc := Fin.ext rfl
      have hb : b = j₀.succ := Fin.ext (by simp only [Fin.val_succ]; change b.1 = a.1 + 1; omega)
      rw [msd_congr (congrArg g ha) (congrArg g hb) _ (g.strictMono j₀.castSucc_lt_succ)]
      exact hle' j₀ ha.le hb.ge
    | succ d ih =>
      intro b hd hab hle'; let jLast : Fin m := ⟨a.1 + 1 + d, by omega⟩
      have hprev : a < jLast.castSucc := by
        rw [Fin.lt_def, Fin.val_castSucc]; change a.1 < a.1 + 1 + d; omega
      have hlast : jLast.castSucc < b := by
        rw [Fin.lt_def, Fin.val_castSucc]; change a.1 + 1 + d < b.1; omega
      have hbeq : b = jLast.succ :=
        Fin.ext (by simp only [Fin.val_succ]; change b.1 = a.1 + 1 + d + 1; omega)
      rw [msd_trans_eq_max (g.strictMono hprev) (g.strictMono hlast), max_le_iff,
        msd_congr rfl (congrArg g hbeq) _ (g.strictMono jLast.castSucc_lt_succ)]
      exact ⟨ih jLast.castSucc (by simp only [Fin.val_castSucc]; rfl) hprev
        (fun j hj1 hj2 ↦ hle' j hj1 (hj2.trans hlast.le)), hle' jLast hprev.le hbeq.ge⟩
  · have h1 : msd (g k.castSucc) (g k.succ) (g.strictMono k.castSucc_lt_succ) ≤
        msd (g a) (g k.succ) (g.strictMono (hak.trans_lt k.castSucc_lt_succ)) := by
      rcases eq_or_lt_of_le hak with ha_eq | ha_lt
      · exact (msd_congr (congrArg g ha_eq) rfl _ _).ge
      · rw [msd_trans_eq_max (g.strictMono ha_lt) (g.strictMono k.castSucc_lt_succ)]
        exact le_max_right _ _
    refine h1.trans ?_
    rcases eq_or_lt_of_le hkb with hb_eq | hb_lt
    · exact (msd_congr rfl (congrArg g hb_eq) _ _).le
    · rw [msd_trans_eq_max (g.strictMono (hak.trans_lt k.castSucc_lt_succ)) (g.strictMono hb_lt)]
      exact le_max_left _ _

private lemma exists_mono_three_of_monotone_emb {N m : ℕ}
    {χ : {e : Finset (Fin N) // e.card = 3} → Fin 2} {col : Fin 2}
    {S : Finset (Fin (2 ^ N))} (hSmono : IsUniformMono 4 (steppingUpColoring χ) col S)
    (g : Fin (m + 1) ↪o Fin (2 ^ N)) (hgS : ∀ k : Fin (m + 1), g k ∈ S)
    (hmon : (StrictMono fun j : Fin m ↦
        msd (g j.castSucc) (g j.succ) (g.strictMono j.castSucc_lt_succ)) ∨
      (StrictAnti fun j : Fin m ↦
        msd (g j.castSucc) (g j.succ) (g.strictMono j.castSucc_lt_succ))) :
    ∃ D : Finset (Fin N), D.card = m ∧ IsUniformMono 3 χ col D := by
  let ψ (j : Fin m) : Fin N := msd (g j.castSucc) (g j.succ) (g.strictMono j.castSucc_lt_succ)
  have hψ_inj : Function.Injective ψ := hmon.elim StrictMono.injective StrictAnti.injective
  refine ⟨univ.image ψ, by rw [card_image_of_injective _ hψ_inj, card_fin],
    isUniformMono_iff.mpr fun E hE hED ↦ ?_⟩
  let J : Finset (Fin m) := univ.filter fun j ↦ ψ j ∈ E
  have hJ_img : J.image ψ = E := by
    ext d; simp only [J, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hd⟩ ↦ hd ▸ hj, fun hdE ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp (hED hdE); exact ⟨j, hdE, rfl⟩
  have hJ_card : J.card = 3 := by rw [← card_image_of_injective J hψ_inj, hJ_img, hE]
  let jEmb : Fin 3 ↪o Fin m := J.orderEmbOfFin hJ_card
  have hE_triple : E = {ψ (jEmb 0), ψ (jEmb 1), ψ (jEmb 2)} := by
    rw [← hJ_img]
    have hJ_eq : J = {jEmb 0, jEmb 1, jEmb 2} := by
      ext x; rw [← mem_coe, ← range_orderEmbOfFin J hJ_card]
      simp only [Set.mem_range, mem_insert, mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by
          fin_cases i; exacts [Or.inl hi.symm, Or.inr (Or.inl hi.symm), Or.inr (Or.inr hi.symm)],
        fun hx ↦ by rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
    rw [hJ_eq, image_insert, image_insert, image_singleton]
  have hj01 : jEmb 0 < jEmb 1 := jEmb.strictMono (by decide)
  have hj12 : jEmb 1 < jEmb 2 := jEmb.strictMono (by decide)
  rcases hmon with hinc | hdec
  · have hrun {a : Fin (m + 1)} {j : Fin m} (haj : a < j.succ) :
        msd (g a) (g j.succ) (g.strictMono haj) = ψ j :=
      msd_eq_of_forall_le g haj (Fin.le_castSucc_iff.mpr haj) le_rfl
        (fun t _ htj ↦ hinc.monotone (Fin.succ_le_succ_iff.mp htj))
    let idx : Fin 4 → Fin (m + 1)
      | 0 => 0 | 1 => (jEmb 0).succ | 2 => (jEmb 1).succ | 3 => (jEmb 2).succ
    have hidx : StrictMono idx := strictMono_fin_four (Fin.succ_pos _)
      (Fin.succ_lt_succ_iff.mpr hj01) (Fin.succ_lt_succ_iff.mpr hj12)
    have hcol4 := eval_steppingUpColoring_of_strictMono hSmono
      (v := fun i ↦ g (idx i)) (g.strictMono.comp hidx) (fun i ↦ hgS (idx i))
    dsimp only [idx] at hcol4
    rw [hrun (Fin.succ_pos _), hrun (Fin.succ_lt_succ_iff.mpr hj01),
      hrun (Fin.succ_lt_succ_iff.mpr hj12),
      stepTripleColor_of_lt χ (hinc hj01) (hinc hj12)] at hcol4
    exact (congrArg χ (Subtype.ext hE_triple)).trans hcol4
  · have hrun {i : Fin m} {b : Fin (m + 1)} (hib : i.castSucc < b) :
        msd (g i.castSucc) (g b) (g.strictMono hib) = ψ i :=
      msd_eq_of_forall_le g hib le_rfl (by rw [Fin.le_def, Fin.val_succ]; exact hib)
        (fun t hit _ ↦ hdec.antitone (Fin.castSucc_le_castSucc_iff.mp hit))
    let idx : Fin 4 → Fin (m + 1)
      | 0 => (jEmb 0).castSucc | 1 => (jEmb 1).castSucc | 2 => (jEmb 2).castSucc | 3 => Fin.last m
    have hidx : StrictMono idx := strictMono_fin_four (Fin.castSucc_lt_castSucc_iff.mpr hj01)
      (Fin.castSucc_lt_castSucc_iff.mpr hj12) (Fin.castSucc_lt_last _)
    have hcol4 := eval_steppingUpColoring_of_strictMono hSmono
      (v := fun i ↦ g (idx i)) (g.strictMono.comp hidx) (fun i ↦ hgS (idx i))
    dsimp only [idx] at hcol4
    rw [hrun (Fin.castSucc_lt_castSucc_iff.mpr hj01), hrun (Fin.castSucc_lt_castSucc_iff.mpr hj12),
      hrun (Fin.castSucc_lt_last _), stepTripleColor_of_gt χ (hdec hj12) (hdec hj01)] at hcol4
    exact (congrArg χ (Subtype.ext hE_triple)).trans hcol4

private lemma fin_congr_lt {α : Type*} [LT α] {n : ℕ} (f : Fin n → α)
    {a b c d : ℕ} {ha : a < n} {hb : b < n} {hc : c < n} {hd : d < n}
    (hac : a = c) (hbd : b = d) (h : f ⟨a, ha⟩ < f ⟨b, hb⟩) : f ⟨c, hc⟩ < f ⟨d, hd⟩ := by
  subst hac; subst hbd; exact h

private lemma strictMono_of_step_fin {α : Type*} [Preorder α] {m : ℕ} (f : Fin m → α)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  have haux : ∀ (a d : ℕ) (ha : a < m) (hb : a + 1 + d < m), f ⟨a, ha⟩ < f ⟨a + 1 + d, hb⟩ := by
    intro a d; induction d with
    | zero => intro _ hb; exact hstep a hb
    | succ d ih => intro ha hb; exact (ih ha (by omega)).trans (hstep (a + 1 + d) (by omega))
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; have hab_nat : a < b := hab
  exact fin_congr_lt f rfl (by omega) (haux a (b - (a + 1)) ha (by omega))

private lemma exists_monotone_half_of_no_local_min {α : Type*} [LinearOrder α] {m : ℕ}
    (hm : 1 ≤ m) (δ : Fin (2 * m) → α)
    (hne : ∀ (i : ℕ) (hi : i + 1 < 2 * m), δ ⟨i, by omega⟩ ≠ δ ⟨i + 1, hi⟩)
    (hno_min : ∀ (i : ℕ) (hi : i + 2 < 2 * m),
      ¬ (δ ⟨i + 1, by omega⟩ < δ ⟨i, by omega⟩ ∧ δ ⟨i + 1, by omega⟩ < δ ⟨i + 2, hi⟩)) :
    (StrictMono fun j : Fin m ↦ δ ⟨j.1, by omega⟩) ∨
      (StrictAnti fun j : Fin m ↦ δ ⟨m + j.1, by omega⟩) := by
  rcases lt_or_gt_of_ne (hne (m - 1) (by omega)) with hmid_lt | hmid_gt
  · left; refine strictMono_of_step_fin (fun j : Fin m ↦ δ ⟨j.1, by omega⟩) fun i hi ↦ ?_
    change δ ⟨i, by omega⟩ < δ ⟨i + 1, by omega⟩
    suffices hback : ∀ d ≤ m - 1, δ ⟨m - 1 - d, by omega⟩ < δ ⟨m - 1 - d + 1, by omega⟩ from
      fin_congr_lt δ (by omega) (by omega) (hback (m - 1 - i) (by omega))
    intro d hd; induction d with
    | zero => exact fin_congr_lt δ (by omega) (by omega) hmid_lt
    | succ d ih =>
      rcases lt_or_gt_of_ne (hne (m - 1 - (d + 1)) (by omega)) with hlt | hgt
      · exact hlt
      · exact False.elim (hno_min (m - 1 - (d + 1)) (by omega)
          ⟨hgt, fin_congr_lt δ (by omega) (by omega) (ih (by omega))⟩)
  · right; change StrictMono fun j : Fin m ↦ OrderDual.toDual (δ ⟨m + j.1, by omega⟩)
    refine strictMono_of_step_fin _ fun i hi ↦ ?_
    change δ ⟨m + (i + 1), by omega⟩ < δ ⟨m + i, by omega⟩
    suffices hfwd : ∀ (d : ℕ) (hd : m - 1 + d + 1 < 2 * m),
        δ ⟨m - 1 + d + 1, hd⟩ < δ ⟨m - 1 + d, by omega⟩ from
      fin_congr_lt δ (by omega) (by omega) (hfwd (i + 1) (by omega))
    intro d hd; induction d with
    | zero => exact fin_congr_lt δ (by omega) (by omega) hmid_gt
    | succ d ih =>
      rcases lt_or_gt_of_ne (hne (m - 1 + d + 1) (by omega)) with hlt | hgt
      · exact False.elim (hno_min (m - 1 + d) (by omega)
          ⟨ih (by omega), fin_congr_lt δ (by omega) (by omega) hlt⟩)
      · exact fin_congr_lt δ (by omega) (by omega) hgt

/-- **Erdős–Hajnal stepping-up bound from $3$-uniform to $4$-uniform hypergraphs**: for every
`3 ≤ m`, `2 ^ (hypergraphRamsey₂ 3 m m - 1) ≤ hypergraphRamsey₂ 4 (2 * m + 1) (2 * m + 1) - 1`. -/
theorem two_pow_pred_hypergraphRamsey₂_three_le_four {m : ℕ} (hm : 3 ≤ m) :
    2 ^ (hypergraphRamsey₂ 3 m m - 1) ≤ hypergraphRamsey₂ 4 (2 * m + 1) (2 * m + 1) - 1 := by
  have hr3_ge : 3 ≤ hypergraphRamsey₂ 3 m m :=
    (hypergraphRamsey₂_self_left 3 3).symm.trans_le (hypergraphRamsey₂_mono hm hm)
  set N := hypergraphRamsey₂ 3 m m - 1
  suffices hlt : 2 ^ N < hypergraphRamsey₂ 4 (2 * m + 1) (2 * m + 1) by omega
  have hnot3 : ¬ IsHypergraphRamsey₂ 3 (Fin N) m m := by rw [← hypergraphRamsey₂_le_iff]; omega
  rw [isHypergraphRamsey₂_iff] at hnot3; push Not at hnot3
  obtain ⟨χ, hχ0, hχ1⟩ := hnot3; by_contra! hle4
  have hex_mono {col : Fin 2} {S : Finset (Fin (2 ^ N))} (hScard : S.card = 2 * m + 1)
      (hSmono : IsUniformMono 4 (steppingUpColoring χ) col S) :
      ∃ D : Finset (Fin N), D.card = m ∧ IsUniformMono 3 χ col D := by
    let g : Fin (2 * m + 1) ↪o Fin (2 ^ N) := S.orderEmbOfFin hScard
    let δ (i : Fin (2 * m)) : Fin N :=
      msd (g i.castSucc) (g i.succ) (g.strictMono i.castSucc_lt_succ)
    have hδ_ne (i : ℕ) (hi : i + 1 < 2 * m) : δ ⟨i, by omega⟩ ≠ δ ⟨i + 1, hi⟩ :=
      msd_ne_adjacent (g.strictMono (⟨i, by omega⟩ : Fin (2 * m)).castSucc_lt_succ)
        (g.strictMono (⟨i + 1, hi⟩ : Fin (2 * m)).castSucc_lt_succ)
    have hconsec (i : ℕ) (hi : i + 2 < 2 * m) :
        stepTripleColor χ (δ ⟨i, by omega⟩) (δ ⟨i + 1, by omega⟩) (δ ⟨i + 2, hi⟩) = col := by
      let idx : Fin 4 → Fin (2 * m + 1)
        | 0 => ⟨i, by omega⟩ | 1 => ⟨i + 1, by omega⟩
        | 2 => ⟨i + 2, by omega⟩ | 3 => ⟨i + 3, by omega⟩
      have hidx : StrictMono idx := strictMono_fin_four (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      exact eval_steppingUpColoring_of_strictMono hSmono (v := fun t ↦ g (idx t))
        (g.strictMono.comp hidx) (fun t ↦ orderEmbOfFin_mem S hScard (idx t))
    let gLeft : Fin (m + 1) ↪o Fin (2 ^ N) := OrderEmbedding.ofStrictMono
      (fun k : Fin (m + 1) ↦ g ⟨k.1, by omega⟩) (fun _ _ hab ↦ g.strictMono (Fin.mk_lt_mk.mpr hab))
    let gRight : Fin (m + 1) ↪o Fin (2 ^ N) := OrderEmbedding.ofStrictMono
      (fun k : Fin (m + 1) ↦ g ⟨m + k.1, by omega⟩)
      (fun _ _ hab ↦ g.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab m)))
    fin_cases col
    · have hno_min (i : ℕ) (hi : i + 2 < 2 * m) :
          ¬ (δ ⟨i + 1, by omega⟩ < δ ⟨i, by omega⟩ ∧ δ ⟨i + 1, by omega⟩ < δ ⟨i + 2, hi⟩) := by
        rintro ⟨h10, h12⟩; have hc := hconsec i hi
        rw [stepTripleColor_of_local_min χ h10 h12] at hc; exact absurd hc (by decide)
      rcases exists_monotone_half_of_no_local_min (by omega) δ hδ_ne hno_min with hL | hR
      · exact exists_mono_three_of_monotone_emb hSmono gLeft
          (fun _ ↦ orderEmbOfFin_mem S hScard _) (Or.inl hL)
      · exact exists_mono_three_of_monotone_emb hSmono gRight
          (fun _ ↦ orderEmbOfFin_mem S hScard _) (Or.inr hR)
    · have hno_max (i : ℕ) (hi : i + 2 < 2 * m) :
          ¬ (OrderDual.toDual (δ ⟨i + 1, by omega⟩) < OrderDual.toDual (δ ⟨i, by omega⟩) ∧
              OrderDual.toDual (δ ⟨i + 1, by omega⟩) < OrderDual.toDual (δ ⟨i + 2, hi⟩)) := by
        rintro ⟨h01, h21⟩; have hc := hconsec i hi
        rw [stepTripleColor_of_local_max χ (OrderDual.toDual_lt_toDual.mp h01)
          (OrderDual.toDual_lt_toDual.mp h21)] at hc
        exact absurd hc (by decide)
      rcases exists_monotone_half_of_no_local_min (α := (Fin N)ᵒᵈ) (by omega)
          (fun i ↦ OrderDual.toDual (δ i))
          (fun i hi ↦ OrderDual.toDual.injective.ne (hδ_ne i hi)) hno_max with hL | hR
      · exact exists_mono_three_of_monotone_emb hSmono gLeft
          (fun _ ↦ orderEmbOfFin_mem S hScard _) (Or.inr hL)
      · exact exists_mono_three_of_monotone_emb hSmono gRight
          (fun _ ↦ orderEmbOfFin_mem S hScard _) (Or.inl hR)
  rcases isHypergraphRamsey₂_iff.mp (hypergraphRamsey₂_le_iff.mp hle4) (steppingUpColoring χ) with
    ⟨S, hSc, hSm⟩ | ⟨T, hTc, hTm⟩
  · obtain ⟨D, hDc, hDm⟩ := hex_mono hSc hSm; exact hχ0 D hDc hDm
  · obtain ⟨D, hDc, hDm⟩ := hex_mono hTc hTm; exact hχ1 D hDc hDm

private lemma hypergraphRamsey₂_le_add_uniformity (r m d : ℕ) :
    hypergraphRamsey₂ r m m ≤ hypergraphRamsey₂ (r + d) (m + d) (m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans
      (by simpa [Nat.add_assoc] using hypergraphRamsey₂_le_succ_uniformity (r + d) (m + d))

/-- **Super-exponential witness against $2^{\binom{k}{s-1}} n$ for $s$-uniform book Ramsey numbers
($s \ge 4$)**: for every `4 ≤ s`, there exists a multiple `k` of `s` such that for all `n : ℕ`,
`2 * 2 ^ (k.choose (s - 1)) * n ≤ uniformBookRamsey₂ s k n`. -/
theorem exists_dvd_two_mul_two_pow_choose_le_uniformBookRamsey₂ {s : ℕ} (hs : 4 ≤ s) :
    ∃ k : ℕ, s ∣ k ∧ ∀ n : ℕ, 2 * 2 ^ (k.choose (s - 1)) * n ≤ uniformBookRamsey₂ s k n := by
  let r : ℕ := 2 ^ (2 * s); let m₀ : ℕ := 2 * r; let t : ℕ := 2 * m₀ + s - 1; let k : ℕ := t * s
  refine ⟨k, dvd_mul_left s t, fun n ↦ ?_⟩
  have hr_ge : 256 ≤ r :=
    (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hstep3 : 2 ^ r ≤ hypergraphRamsey₂ 3 (m₀ + 1) (m₀ + 1) - 1 := by
    simpa [m₀] using two_pow_div_two_le_pred_hypergraphRamsey₂_three_succ (by omega : 3 ≤ m₀)
  have hstep4 : 2 ^ (2 ^ r) ≤ hypergraphRamsey₂ 4 (2 * m₀ + 3) (2 * m₀ + 3) - 1 :=
    calc 2 ^ (2 ^ r)
        ≤ 2 ^ (hypergraphRamsey₂ 3 (m₀ + 1) (m₀ + 1) - 1) := Nat.pow_le_pow_right (by decide) hstep3
      _ ≤ hypergraphRamsey₂ 4 (2 * (m₀ + 1) + 1) (2 * (m₀ + 1) + 1) - 1 :=
          two_pow_pred_hypergraphRamsey₂_three_le_four (by omega : 3 ≤ m₀ + 1)
      _ = hypergraphRamsey₂ 4 (2 * m₀ + 3) (2 * m₀ + 3) - 1 := by
          rw [show 2 * (m₀ + 1) + 1 = 2 * m₀ + 3 by ring]
  have hunif : hypergraphRamsey₂ 4 (2 * m₀ + 3) (2 * m₀ + 3) ≤ hypergraphRamsey₂ s t t := by
    have h := hypergraphRamsey₂_le_add_uniformity 4 (2 * m₀ + 3) (s - 4)
    rwa [show 4 + (s - 4) = s by omega, show 2 * m₀ + 3 + (s - 4) = t by omega] at h
  have hs_lt : s < 2 ^ s := Nat.lt_two_pow_self
  have hs_lt_r : s < r := hs_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ 2 * s))
  have ht_lt : t < 2 ^ (2 * s + 3) :=
    (show t < 8 * r by omega).trans_eq (by dsimp [r]; rw [pow_add]; ring)
  have hk_lt : k < 2 ^ (3 * s + 3) := (Nat.mul_lt_mul'' ht_lt hs_lt).trans_eq
    (by rw [← pow_add, show 2 * s + 3 + s = 3 * s + 3 by ring])
  have hexp_le_r : s * (3 * s + 3) ≤ r := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hs2 : 4 + d ≤ 2 ^ (2 + d) := by
      rw [pow_add]; linarith [Nat.mul_le_mul_left 4 (Nat.lt_two_pow_self (n := d))]
    calc (4 + d) * (3 * (4 + d) + 3)
        ≤ 2 ^ (2 + d) * (4 * 2 ^ (2 + d)) :=
          Nat.mul_le_mul hs2 ((by omega : 3 * (4 + d) + 3 ≤ 4 * (4 + d)).trans
            (Nat.mul_le_mul_left 4 hs2))
      _ ≤ 2 ^ (4 + d) * 2 ^ (4 + d) := by
          rw [show 4 * 2 ^ (2 + d) = 2 ^ (4 + d) by
            rw [show 4 + d = 2 + (2 + d) by omega, pow_add 2 2 (2 + d)]; ring]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = r := by dsimp [r]; rw [← pow_add, two_mul]
  have hchoose_lt : k.choose (s - 1) < 2 ^ r :=
    calc k.choose (s - 1) ≤ (s - 1)! * k.choose (s - 1) :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = k.descFactorial (s - 1) := (Nat.descFactorial_eq_factorial_mul_choose k (s - 1)).symm
      _ ≤ k ^ s := (Nat.descFactorial_le_pow k (s - 1)).trans
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega : 0 < t) (by omega)) (by omega))
      _ < 2 ^ (s * (3 * s + 3)) :=
          (Nat.pow_lt_pow_left hk_lt (by omega)).trans_eq (by rw [← pow_mul, mul_comm])
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hexp_le_r
  have hpow_le : 2 * 2 ^ (k.choose (s - 1)) ≤ hypergraphRamsey₂ s (k / s) (k / s) - 1 := by
    rw [show k / s = t from Nat.mul_div_cancel t (by omega : 0 < s),
      show 2 * 2 ^ (k.choose (s - 1)) = 2 ^ (1 + k.choose (s - 1)) by rw [pow_add, pow_one]]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 1 + k.choose (s - 1) ≤ 2 ^ r)).trans
      (hstep4.trans (Nat.sub_le_sub_right hunif 1))
  exact (Nat.mul_le_mul_right n hpow_le).trans
    (mul_pred_hypergraphRamsey₂_le_uniformBookRamsey₂ (by omega : 3 ≤ s) (dvd_mul_left s t) n)

/-- **Disproof of $r(B_n^{(k, s)}) = 2^{\binom{k}{s-1}} n + o(n)$ for every uniformity $s \ge 4$**:
for all `4 ≤ s`, it is false that `uniformBookRamsey₂ s k n - 2 ^ (k.choose (s - 1)) * n` is
$o(n)$ as $n \to \infty$ for every `k : ℕ`. -/
theorem not_forall_uniformBookRamsey₂_sub_two_pow_choose_isLittleO {s : ℕ} (hs : 4 ≤ s) :
    ¬ ∀ k : ℕ,
      (fun n : ℕ ↦ (uniformBookRamsey₂ s k n : ℝ) - (2 : ℝ) ^ (k.choose (s - 1)) * (n : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  intro hall
  obtain ⟨k, -, hk⟩ := exists_dvd_two_mul_two_pow_choose_le_uniformBookRamsey₂ hs
  let C : ℝ := (2 : ℝ) ^ (k.choose (s - 1))
  refine not_isLittleO_atTop_of_linear_lower (by positivity : 0 < C) (fun n _ ↦ ?_) (hall k)
  have hreal : ((2 * 2 ^ (k.choose (s - 1)) * n : ℕ) : ℝ) ≤ (uniformBookRamsey₂ s k n : ℝ) :=
    Nat.cast_le.mpr (hk n)
  push_cast at hreal; dsimp only [C]; linarith

end HypergraphSteppingUp

end Papers.arxiv_1808_03157
